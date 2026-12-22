module
import all RamseyC11.SixClique.Part01
import all RamseyC11.FiveClique.Part02
import all RamseyC11.CliqueEarChecking

section
namespace RamseyC11

open RamseyC9

/-- Reach an exterior vertex from a fixed set using a short simple path. -/
def EarLayerReach {G : Graph n} (start outside : List (Fin n)) (d : Nat) (x : Fin n) : Prop :=
  ∃ y∈start, ∃ l≤d, G.HasPathIn l y x outside

theorem EarLayerReach.mono {G : Graph n} {start outside : List (Fin n)} {x : Fin n} {d e : Nat}
    (h : d≤e) (r : EarLayerReach (G:=G) start outside d x) :
    EarLayerReach (G:=G) start outside e x := by
  obtain ⟨y,hy,l,ld,P⟩ := r
  exact ⟨y,hy,l,Nat.le_trans ld h,P⟩

theorem EarLayerReach.step {G : Graph n} {start outside : List (Fin n)}
    {x z : Fin n} {d : Nat} (r : EarLayerReach (G:=G) start outside d x)
    (xz : G.Adj x z) (zr : z∈outside) :
    EarLayerReach (G:=G) start outside (d+1) z := by
  obtain ⟨y,hy,l,ld,P,within⟩ := r
  by_cases present : ∃ i, P.vertex i = z
  · obtain ⟨i,hit⟩ := present
    let first : Fin (l+1) := ⟨0,by omega⟩
    have orig : P.vertex first = y := P.first
    let q := P.segment first i (by change 0 ≤ i.val; omega)
    refine ⟨y,hy,i.val,by have := i.isLt; omega,q.reframe orig hit,?_⟩
    intro j
    simpa only [q,Graph.SimplePath.reframe,Graph.SimplePath.segment] using
      within ⟨first.val+j.val,by
        have a := i.isLt
        have b := j.isLt
        change j.val < i.val - 0 + 1 at b
        change 0+j.val<l+1
        omega⟩
  · refine ⟨y,hy,l+1,by omega,P.snoc z (fun i eq => present ⟨i,eq⟩) xz,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa [Graph.SimplePath.snoc] using zr
    | cast i => simpa [Graph.SimplePath.snoc] using within i

def earLayerAdmits (n fixed a b : Nat) : Bool :=
  decide (a ≤ b ∧ densityMinDegree n+1 ≤ b+fixed ∧ densityMinDegree n+1 ≤ n-a ∧
    densityBound n < sideCap (b+fixed) + sideCap (n-a))

/-- Relax a layer to all pairs of cardinalities allowed by the separator
bounds. The least possible next cardinality is still a lower bound. -/
def earLayerNext (n room fixed initial : Nat) : Nat :=
  ((List.range (room+1)).filter fun b => (List.range (b+1)).any fun a =>
    decide (initial ≤ a) && earLayerAdmits n fixed a b).foldr min (room+1)

def earLayerLower (n room fixed : Nat) : Nat → Nat → Nat
  | 0, initial => initial
  | steps+1, initial =>
    earLayerLower n room fixed steps (earLayerNext n room fixed initial)

private theorem foldr_min_le_of_mem {xs : List Nat} {x k : Nat} (h : x∈xs) :
    xs.foldr min k ≤ x := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih rest)

private theorem earLayerNext_bound {n room fixed initial a b : Nat}
    (lower : initial≤a) (roomB : b≤room) (step : earLayerAdmits n fixed a b=true) :
    earLayerNext n room fixed initial≤b := by
  apply foldr_min_le_of_mem
  apply List.mem_filter.mpr
  have growing : a ≤ b :=
    (show a≤b ∧ _ from of_decide_eq_true step).1
  exact ⟨List.mem_range.mpr (by omega),List.any_eq_true.mpr
    ⟨a,List.mem_range.mpr (by omega),Bool.and_eq_true_iff.mpr ⟨decide_eq_true lower,step⟩⟩⟩

private theorem earLayerLower_bound {n room fixed initial radius : Nat} (counts : Nat → Nat)
    (initialBound : initial≤counts 0) (roomBound : ∀ i≤radius, counts i≤room)
    (steps : ∀ i<radius, earLayerAdmits n fixed (counts i) (counts (i+1))=true) :
    earLayerLower n room fixed radius initial≤counts radius := by
  induction radius generalizing initial counts with
  | zero => exact initialBound
  | succ radius ih =>
    apply ih (fun i => counts (i+1))
    · exact earLayerNext_bound initialBound (roomBound 1 (by omega)) (steps 0 (by omega))
    · intro i hi
      exact roomBound (i+1) (by omega)
    · intro i hi
      exact steps (i+1) (by omega)

open Classical in
/-- The exterior is partitioned into layers from `start`. Each initial
segment and the remaining core give the two sides of a hereditary cut. -/
theorem earLayerReachCount {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin m→Fin n} (F : AttachmentFrame f) (fixed : Fin m→Bool)
    (hasOpposite : ∃ i, fixed i=false) (start : List (Fin n))
    (startSub : start⊆F.out) (startNd : start.Nodup)
    (initial radius : Nat) (pos : 0<initial) (enough : initial≤start.length)
    (closed : ∀ d≤radius, ∀ x, EarLayerReach (G:=G) start F.out d x →
      ∀ i, fixed i=false → ¬G.Adj x (f i)) :
    earLayerLower n (n-m) ((List.finRange m).countP fixed) (radius+1) initial ≤
      (F.out.filter (fun x => decide (EarLayerReach (G:=G) start F.out (radius+1) x))).length := by
  classical
  let core := labelList f
  let S₀ := ((List.finRange m).filter fixed).map f
  let Q := ((List.finRange m).filter (fun i => !fixed i)).map f
  let s := S₀.length
  have sEq : s = (List.finRange m).countP fixed := by
    simp [s,S₀,List.countP_eq_length_filter]
  have corePart : (Q++S₀).Perm core := by
    change ((((List.finRange m).filter (fun i => !fixed i)).map f) ++
      (((List.finRange m).filter fixed).map f)).Perm ((List.finRange m).map f)
    rw [← List.map_append]
    exact (List.perm_append_comm.trans (List.filter_append_perm fixed _)).map f
  have qNonempty : Q≠[] := by
    obtain ⟨i,eq⟩ := hasOpposite
    have yes : f i∈Q := List.mem_map.mpr ⟨i,List.mem_filter.mpr
      ⟨List.mem_finRange _,by simp [eq]⟩,rfl⟩
    intro none
    simp [none] at yes
  let ball (d : Nat) := F.out.filter (fun x => decide (EarLayerReach (G:=G) start F.out d x))
  let counts (d : Nat) := (ball d).length
  have ballMem (d : Nat) (x : Fin n) : x∈ball d ↔
      x∈F.out ∧ EarLayerReach (G:=G) start F.out d x := by simp [ball]
  have ballNd (d : Nat) : (ball d).Nodup := F.nodup.filter _
  have small (d : Nat) : counts d≤F.out.length := List.length_filter_le ..
  have ordered {a b : Nat} (ab : a≤b) : ball a ⊆ ball b := fun x hx => by
    obtain ⟨inOut,reach⟩ := (ballMem _ _).mp hx
    exact (ballMem _ _).mpr ⟨inOut,reach.mono ab⟩
  have first : start ⊆ ball 0 := fun x hx => (ballMem _ _).mpr ⟨startSub hx,
    x,hx,0,Nat.le_refl _,Graph.SimplePath.single G x,fun _ => startSub hx⟩
  have initialBound : initial≤counts 0 := Nat.le_trans enough (startNd.length_le_of_subset first)
  have size := F.size
  have exactRoom : F.out.length=n-m := by omega
  have step (d : Nat) (dd : d≤radius) :
      earLayerAdmits n s (counts d) (counts (d+1))=true := by
    let A := ball d
    let rest := F.out.filter (fun x => decide (x∉A))
    let later (x : Fin n) := decide (x∈ball (d+1))
    let next := rest.filter later
    let far := rest.filter (fun x => !later x)
    let S := next++S₀
    let B := far++Q
    have bAgain : (A++rest).Perm F.out := by
      have rEq : rest = F.out.filter (fun x => !decide (EarLayerReach (G:=G) start F.out d x)) := by
        apply List.filter_congr
        intro x hx
        simp [A,ballMem,hx]
      rw [rEq]
      exact List.filter_append_perm _ _
    have after : (far++next).Perm rest :=
      List.perm_append_comm.trans (List.filter_append_perm later rest)
    have rearranged : (A++B++S).Perm ((A++(far++next))++(Q++S₀)) := by
      have p := ((List.perm_append_comm : (Q++next).Perm (next++Q)).append_left (A++far)).append_right S₀
      simpa only [B,S,List.append_assoc] using p
    have part : (A++B++S).Perm (List.finRange n) :=
      rearranged.trans (((after.append_left A).trans bAgain).append corePart |>.trans F.partition.symm)
    have Apos : A≠[] := by
      intro emp
      have hle : (ball 0).length≤A.length := (ballNd 0).length_le_of_subset (ordered (Nat.zero_le d))
      rw [emp] at hle
      change counts 0 ≤ 0 at hle
      omega
    have Bpos : B≠[] := by
      intro emp
      exact qNonempty (List.append_eq_nil_iff.mp emp).2
    have off : ∀ a∈A, ∀ b∈B, ¬G.Adj a b := by
      intro a ha b hb edge
      have r := ((ballMem _ _).mp ha).2
      rcases List.mem_append.mp hb with hh|hh
      · obtain ⟨hr,no⟩ := List.mem_filter.mp hh
        have br := (List.mem_filter.mp hr).1
        have reached := r.step edge br
        have there := (ballMem _ _).mpr ⟨br,reached⟩
        simp [later,there] at no
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
        have nz : fixed i=false := by simpa using (List.mem_filter.mp hi).2
        exact closed d dd a r i nz edge
    have Aplus : (A++next).Perm (ball (d+1)) := by
      have nd : (A++next).Nodup := (bAgain.nodup_iff.mpr F.nodup).sublist
        ((List.filter_sublist : next.Sublist rest).append_left A)
      apply (List.perm_ext_iff_of_nodup nd (ballNd (d+1))).mpr
      intro x
      simp only [List.mem_append]
      constructor
      · intro h
        exact h.elim (fun ha => ordered (by omega) ha) (fun e => of_decide_eq_true (List.mem_filter.mp e).2)
      · intro e
        by_cases yes : x∈A
        · exact .inl yes
        · exact .inr (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨((ballMem _ _).mp e).1,decide_eq_true yes⟩,decide_eq_true e⟩)
    have edgeBudget := separatorBounds h A B S part Apos Bpos off
    have grow := (ballNd d).length_le_of_subset (ordered (by omega : d≤d+1))
    have total := part.length_eq
    have pLen := Aplus.length_eq
    simp only [List.length_append,List.length_finRange] at total pLen
    change A.length + next.length = counts (d+1) at pLen
    have leftLen : A.length+S.length=counts (d+1)+s := by
      change A.length+(next++S₀).length=counts (d+1)+S₀.length
      rw [List.length_append,← Nat.add_assoc,pLen]
    have rightLen : B.length+S.length=n-counts d := by
      have eq : A.length=counts d := rfl
      omega
    rw [leftLen,rightLen] at edgeBudget
    exact decide_eq_true ⟨grow,edgeBudget⟩
  rw [← sEq]
  exact earLayerLower_bound counts initialBound
    (fun i _ => exactRoom ▸ small i) (fun i hi => step i (by omega))

theorem earLayerRoom {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin m→Fin n} (F : AttachmentFrame f) (fixed : Fin m→Bool)
    (hasOpposite : ∃ i, fixed i=false) (start : List (Fin n))
    (startSub : start⊆F.out) (startNd : start.Nodup)
    (initial radius : Nat) (pos : 0<initial) (enough : initial≤start.length)
    (closed : ∀ d≤radius, ∀ x, EarLayerReach (G:=G) start F.out d x →
      ∀ i, fixed i=false → ¬G.Adj x (f i)) :
    earLayerLower n (n-m) ((List.finRange m).countP fixed) (radius+1) initial≤n-m := by
  have partition := F.size
  exact Nat.le_trans (earLayerReachCount h F fixed hasOpposite start startSub startNd
    initial radius pos enough closed) (Nat.le_trans (List.length_filter_le _ F.out) (by omega))

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option maxRecDepth 4096

private theorem two_site_layer_budget : ∀ (n : Fin 42) (k : Fin 5),
    (n.val=29 ∨ n.val=30 ∨ (32≤n.val ∧ n.val≤41)) →
    (k.val=3 ∨ k.val=4) →
    n.val-(k.val+2) < earLayerLower n.val (n.val-(k.val+2)) 2 7 7 := by
  decide +kernel

/-- The two deleted vertices support a set of at least seven vertices
with empty attachment profiles. With no ear through distance six,
the separator bounds exhaust the available exterior. -/
private theorem zero_layers_of_two_sites {G : Graph n} (h : MinimalDensityCounterexample G)
    {c : Fin k→Fin n} (A : AttachmentFrame c) (width : k=3 ∨ k=4)
    (noPath : ∀ d, 2≤d → d≤8 → ¬ A.HasEarPath G d)
    {x y : Fin n} (hx : x∈A.out) (hy : y∈A.out) (xy : G.Adj x y)
    (degree : 8≤G.degreeIn A.out y)
    (zero : ∀ z∈A.out, z≠x → G.Adj y z → ∀ i, ¬G.Adj z (c i))
    (anchors : ∀ i, (∃ j, i≠j ∧ G.Adj y (c j)) ∨ (∃ j, i≠j ∧ G.Adj x (c j))) :
    False := by
  classical
  let v (i : Fin 2) := if i=0 then x else y
  have vIn : Function.Injective v := by
    intro i j eq
    rcases (show ∀ t : Fin 2, t=0 ∨ t=1 by decide) i with rfl|rfl <;>
      rcases (show ∀ t : Fin 2, t=0 ∨ t=1 by decide) j with rfl|rfl <;> simp [v] at eq ⊢
    · exact (adj_ne xy eq).elim
    · exact (adj_ne xy eq.symm).elim
  have vOut (i : Fin 2) : v i∈A.out := by
    rcases (show ∀ t : Fin 2, t=0 ∨ t=1 by decide) i with rfl|rfl <;> simp [v,hx,hy]
  let f := glueLabels c v
  obtain ⟨F⟩ := exists_attachmentFrame f (injection_on_extension A vIn vOut)
  have inOld {z : Fin n} (hz : z∈F.out) : z∈A.out := frame_mem_of_fresh A (fun i e =>
    F.fresh z hz (i.castAdd 2) (by simpa only [f,glueLabels,Fin.addCases_left] using e))
  have awayX {z : Fin n} (hz : z∈F.out) : z≠x :=
    fun e => F.fresh z hz (Fin.natAdd k (0:Fin 2))
      (by simpa [f,glueLabels,v,Fin.addCases_right] using e)
  have awayY {z : Fin n} (hz : z∈F.out) : z≠y :=
    fun e => F.fresh z hz (Fin.natAdd k (1:Fin 2))
      (by simpa [f,glueLabels,v,Fin.addCases_right] using e)
  have ext {z : Fin n} (hz : z∈A.out) (nx : z≠x) (ny : z≠y) : z∈F.out := by
    apply frame_mem_of_fresh F
    intro i edge
    induction i using Fin.addCases with
    | left i => exact A.fresh z hz i (by simpa only [f,glueLabels,Fin.addCases_left] using edge)
    | right j =>
      rcases (show ∀ t : Fin 2, t=0 ∨ t=1 by decide) j with rfl|rfl
      · exact nx (by simpa [f,glueLabels,v,Fin.addCases_right] using edge)
      · exact ny (by simpa [f,glueLabels,v,Fin.addCases_right] using edge)
  let Y := F.out.filter (fun z => decide (G.Adj y z))
  have Ymem (z : Fin n) : z∈Y ↔ z∈F.out ∧ G.Adj y z := by simp [Y]
  have enough : 7≤Y.length := by
    have cap := degree_count_of_bounded_cover (G:=G) (x:=y) A.nodup (S:=x::Y) (fun z hz e => by
      by_cases zx : z=x
      · exact List.mem_cons.mpr (.inl zx)
      · exact List.mem_cons.mpr (.inr ((Ymem z).mpr
          ⟨ext hz zx (fun same => G.loopless y (same ▸ e)),e⟩)))
    simp only [List.length_cons] at cap
    omega
  let fixed (i : Fin (k+2)) := decide (k≤i.val)
  have siteCount : (List.finRange (k+2)).countP fixed=2 := by
    rcases width with rfl|rfl <;> decide
  have opposite : ∃ i, fixed i=false := by
    have positive : 0<k := by rcases width with rfl|rfl <;> decide
    exact ⟨(⟨0,positive⟩ : Fin k).castAdd 2,decide_eq_false (by simp; omega)⟩
  have room := earLayerRoom h F fixed opposite Y
    (fun z hz => ((Ymem z).mp hz).1) (F.nodup.filter _)
    7 6 (by decide) enough (fun d dd t reaches i unprotected e => by
      induction i using Fin.addCases with
      | right j =>
        have yes : fixed (Fin.natAdd k j)=true := by unfold fixed; exact decide_eq_true (by simp)
        rw [yes] at unprotected
        contradiction
      | left i =>
        have edge : G.Adj t (c i) := by simpa only [f,glueLabels,Fin.addCases_left] using e
        obtain ⟨z,hz,l,ld,P,loc⟩ := reaches
        have zy := ((Ymem z).mp hz).2
        by_cases empty : l=0
        · subst l
          have eq : z=t := P.first.symm.trans P.last
          exact zero z (inOld ((Ymem z).mp hz).1) (awayX ((Ymem z).mp hz).1) zy i (eq ▸ edge)
        have stayed (j : Fin (l+1)) : P.reverse.vertex j∈A.out := inOld (loc j.rev)
        obtain ⟨T,locT,shape⟩ := push_path P.reverse stayed (G.symmetric zy) hy
          (fun j => awayY (loc j.rev))
        rcases anchors i with ⟨j,ij,yj⟩|⟨j,ij,xj⟩
        · exact noPath (l+1) (by omega) (by omega) ⟨t,y,i,j,ij,edge,yj,T,locT⟩
        · obtain ⟨U,locU,_⟩ := push_path T locT (G.symmetric xy) hx (fun j eq => by
            rcases shape j with same|⟨q,same⟩
            · exact (adj_ne xy) (eq.symm.trans same)
            · exact awayX (loc q.rev) (same.symm.trans eq))
          exact noPath (l+1+1) (by omega) (by omega) ⟨t,x,i,j,ij,edge,xj,U,locU⟩)
  rw [siteCount] at room
  have klt : k<5 := by rcases width with rfl|rfl <;> decide
  have top := h.orderUpper
  exact Nat.not_lt_of_ge room (two_site_layer_budget ⟨n,by omega⟩ ⟨k,klt⟩ h.remaining_order width)


/-- Without exterior paths of length two through eight between distinct
labels, every attachment is simple and different labels are nonadjacent. -/
private theorem simple_attachments_of_no_ears {G : Graph n} (h : MinimalDensityCounterexample G)
    {c : Fin k→Fin n} (A : AttachmentFrame c) (width : k=3 ∨ k=4)
    (clique : ∀ i j, i≠j → G.Adj (c i) (c j)) (noLarger : ¬G.ContainsClique (k+1))
    (noPath : ∀ d, 2≤d → d≤8 → ¬A.HasEarPath G d) :
    (∀ x∈A.out, G.degreeIn (labelList c) x≤1) ∧
    (∀ x∈A.out, ∀ i j, G.Adj x (c i) → G.Adj x (c j) → i=j) ∧
    (∀ x y, x∈A.out → y∈A.out → ∀ i j, i≠j → G.Adj x (c i) → G.Adj y (c j) → ¬G.Adj x y) := by
  classical
  let R := A.out
  let q := G.degreeIn (labelList c)
  let D := R.filter (fun x => decide (2≤q x))
  have dMem (x : Fin n) : x∈D ↔ x∈R ∧ 2≤q x := by simp [D]
  have deg (x : Fin n) : 9 ≤ G.degreeIn R x + q x := by
    have d := minimum_degree_nine h x
    rwa [A.degree_split] at d
  have atMostThree (x : Fin n) (hx : x∈R) : q x≤3 := by
    have cap := clique_contact_cap A clique noLarger hx
    change q x≤k-1 at cap
    rcases width with e|e <;> omega
  have noTwoFromDouble {x z : Fin n} (xd : x∈D) (pos : 0<q z)
      (path : G.HasPathIn 2 x z R) : False := by
    obtain ⟨j,zj⟩ := A.contact_of_positive pos
    obtain ⟨i,ij,xi⟩ := A.different_contact_of_double ((dMem x).mp xd).2 j
    exact noPath 2 (by decide) (by decide) ⟨x,z,i,j,ij,xi,zj,path⟩
  have positive (x : Fin n) (i : Fin k) (e : G.Adj x (c i)) : 0<q x := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact List.countP_eq_zero.mp zero (c i) (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
      (decide_eq_true e)
  have simple (x : Fin n) (hx : x∈R) : q x≤1 := by
    apply Nat.le_of_not_gt
    intro big
    have xd : x∈D := (dMem x).mpr ⟨hx,big⟩
    have few : G.degreeIn D x ≤ 1 := by
      apply degree_le_one_of_unique (A.nodup.filter _)
      intro y hy z hz xy xz
      by_cases e : y=z
      · exact e
      · exact (noTwoFromDouble hy (by have hz' := ((dMem z).mp hz).2; omega)
          (G.pathIn_two e (G.symmetric xy) xz ((dMem y).mp hy).1 hx ((dMem z).mp hz).1)).elim
    obtain ⟨y,hy,xy,out⟩ := G.neighbour_outside_given_list A.nodup
      (D.filter (fun z => decide (G.Adj x z))) (x:=x) (by
        rw [← List.countP_eq_length_filter]
        change G.degreeIn D x < G.degreeIn R x
        have := atMostThree x hx
        have := deg x
        omega)
    have qy : q y≤1 := by
      apply Nat.le_of_not_gt
      intro many
      exact out (List.mem_filter.mpr ⟨(dMem _).mpr ⟨hy,many⟩,decide_eq_true xy⟩)
    exact zero_layers_of_two_sites h A width noPath hx hy xy (by change 8≤G.degreeIn R y; have := deg y; omega)
      (fun z hz ne yz i zi => noTwoFromDouble xd (positive z i zi)
        (G.pathIn_two ne.symm xy yz hx hy hz))
      (fun j => .inr (by
        obtain ⟨i,ij,a⟩ := A.different_contact_of_double big j
        exact ⟨i,ij.symm,a⟩))
  have unique {x : Fin n} (hx : x∈R) {i j : Fin k}
      (xi : G.Adj x (c i)) (xj : G.Adj x (c j)) : i=j := by
    apply Classical.byContradiction
    intro ne
    have diff : c i≠c j := fun e => ne (A.injective e)
    have sub : [c i,c j]⊆labelList c := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩
    have bound := G.degreeIn_le_of_subset (by simp [diff]) sub x
    have low : 2≤q x := by simpa [Graph.degreeIn,xi,xj,q] using bound
    have := simple x hx
    omega
  have neighbour_label {x y z : Fin n} (hx : x∈R) (hy : y∈R) (hz : z∈R)
      {i j : Fin k} (xi : G.Adj x (c i)) (zj : G.Adj z (c j))
      (xy : G.Adj x y) (yz : G.Adj y z) : j=i := by
    by_cases eq : x=z
    · exact (unique hx xi (eq.symm ▸ zj)).symm
    apply Classical.byContradiction
    intro ne
    exact noPath 2 (by decide) (by decide)
      ⟨x,z,i,j,Ne.symm ne,xi,zj,G.pathIn_two eq xy yz hx hy hz⟩
  let Leaf (u v : Fin n) := ∀ z∈R, 0<q z → G.Adj u z → z=v
  have leafCase {x y : Fin n} (hx : x∈R) (hy : y∈R)
      {i j : Fin k} (ij : i≠j) (xi : G.Adj x (c i)) (yj : G.Adj y (c j))
      (xy : G.Adj x y) (leaf : Leaf x y) : False := by
    exact zero_layers_of_two_sites h A width noPath hy hx (G.symmetric xy) (by
      change 8≤G.degreeIn R x
      have := simple x hx
      have := deg x
      omega)
      (fun z hz zy xz i zi => zy (leaf z hz (positive z i zi) xz))
      (fun l => if same : l=i then .inr ⟨j,same ▸ ij,yj⟩ else .inl ⟨i,same,xi⟩)
  refine ⟨simple,fun x hx i j => unique hx (i:=i) (j:=j),?_⟩
  intro x y hx hy i j ij xi yj xy
  by_cases lx : Leaf x y
  · exact leafCase hx hy ij xi yj xy lx
  · apply leafCase hy hx ij.symm yj xi (G.symmetric xy)
    intro z hz pos yz
    by_cases zx : z=x
    · exact zx
    exfalso
    have more : ∃ t∈R, 0<q t ∧ G.Adj x t ∧ t≠y := by
      apply Classical.byContradiction
      intro none
      apply lx
      intro t ht tp xt
      exact Classical.byContradiction (fun ne => none ⟨t,ht,tp,xt,ne⟩)
    obtain ⟨t,ht,tp,xt,ty⟩ := more
    obtain ⟨a,za⟩ := A.contact_of_positive pos
    obtain ⟨b,tb⟩ := A.contact_of_positive tp
    have ai := neighbour_label hx hy hz xi za xy yz
    have bj := neighbour_label hy hx ht yj tb (G.symmetric xy) xt
    subst a
    subst b
    have tz : t≠z := fun eq => ij ((unique ht tb (eq.symm ▸ za)).symm)
    exact noPath 3 (by decide) (by decide) ⟨t,z,j,i,ij.symm,tb,za,
      G.pathIn_three ty tz (Ne.symm zx) (G.symmetric xt) xy yz ht hx hy hz⟩


private theorem four_cut_floor : ∀ n : Fin 42,
    (n.val=29 ∨ n.val=30 ∨ (32≤n.val ∧ n.val≤41)) →
    27 + 6 ≤ incidentFloor n.val 4 := by decide +kernel

/-- A four-clique in the minimal graph has an ear of length four to seven. -/
theorem fourClique_has_ear_through_seven {G : Graph n} (h : MinimalDensityCounterexample G)
    {c : Fin 4→Fin n} (A : AttachmentFrame c)
    (clique : ∀ i j, i≠j → G.Adj (c i) (c j)) :
    ∃ d, 2≤d ∧ d≤5 ∧ A.HasEarPath G d := by
  classical
  apply Classical.byContradiction
  intro absent
  have noPaths (d : Nat) (low : 2≤d) (hi : d≤8) : ¬A.HasEarPath G d := by
    if small : d≤5 then exact fun e => absent ⟨d,low,small,e⟩
    else exact no_long_clique_ear A clique h.restrictions.noCycle (by omega) hi
  obtain ⟨simple,unique,off⟩ := simple_attachments_of_no_ears h A (.inr rfl) clique
    h.no_five_clique noPaths
  let R := A.out
  let L (i : Fin 4) := R.filter (fun z => decide (G.Adj z (c i)))
  have memL (i : Fin 4) (z : Fin n) : z∈L i ↔ z∈R ∧ G.Adj z (c i) := by simp [L]
  have lenL (i : Fin 4) : (L i).length=G.degreeIn R (c i) := by
    unfold L Graph.degreeIn
    rw [List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro z _
    exact Bool.eq_iff_iff.mpr ⟨fun e => decide_eq_true (G.symmetric (of_decide_eq_true e)),
      fun e => decide_eq_true (G.symmetric (of_decide_eq_true e))⟩
  let bubble (i : Fin 4) := R.filter (fun z => decide (z∈L i ∨ ∃ x∈L i, G.Adj x z))
  have membership (i : Fin 4) (z : Fin n) :
      z∈bubble i ↔ z∈R ∧ (z∈L i ∨ ∃ x∈L i, G.Adj x z) := by simp [bubble]
  have bNd (i : Fin 4) : (bubble i).Nodup := A.nodup.filter _
  have bSub (i : Fin 4) : bubble i⊆R := fun z hz => ((membership i z).mp hz).1
  have within (i : Fin 4) {z : Fin n} (hz : z∈L i) : z∈bubble i :=
    (membership i z).mpr ⟨((memL i z).mp hz).1,.inl hz⟩
  have enough (i : Fin 4) : 6≤(L i).length := by
    rw [lenL]
    have d := minimum_degree_nine h (c i)
    rw [A.degree_split] at d
    have small : G.degreeIn (labelList c) (c i)≤3 := by
      simpa [labelList] using G.degreeIn_le_pred_length
        (xs:=labelList c) (x:=c i) (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    change 6 ≤ G.degreeIn A.out (c i)
    omega
  have bBig (i : Fin 4) : 9≤(bubble i).length := by
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (Nat.lt_of_lt_of_le (by decide) (enough i))
    have low := minimum_degree_nine h x
    rw [A.degree_split] at low
    have small := simple x ((memL i x).mp hx).1
    have bound := nodup_length_bound_from_neighbours A.nodup (within i hx)
      (fun z hz e => (membership i z).mpr ⟨hz,.inr ⟨x,hx,e⟩⟩)
    omega
  have disjoint (i j : Fin 4) (ij : i≠j) (z : Fin n) (zi : z∈bubble i) (zj : z∈bubble j) : False := by
    have good (i : Fin 4) (z : Fin n) (e : z∈bubble i) :
        ∃ x∈L i, x=z ∨ G.Adj x z := by
      rcases ((membership i z).mp e).2 with own|⟨x,hx,near⟩
      · exact ⟨z,own,.inl rfl⟩
      · exact ⟨x,hx,.inr near⟩
    obtain ⟨x,hx,fromI⟩ := good i z zi
    obtain ⟨y,hy,fromJ⟩ := good j z zj
    obtain ⟨xr,xi⟩ := (memL i x).mp hx
    obtain ⟨yr,yj⟩ := (memL j y).mp hy
    have ne : x≠y := fun e => ij (unique x xr i j xi (e.symm ▸ yj))
    rcases fromI with rfl|zx <;> rcases fromJ with rfl|zy
    · exact ne rfl
    · exact off x y xr yr i j ij xi yj (G.symmetric zy)
    · exact off x y xr yr i j ij xi yj zx
    · exact noPaths 2 (by decide) (by decide)
        ⟨x,y,i,j,ij,xi,yj,G.pathIn_two ne zx (G.symmetric zy) xr (bSub i zi) yr⟩
  have partitionBound := length_disjoint_bubbles (List.nodup_finRange 4) bubble
    (fun i _ => bNd i) (fun i _ => bSub i) (fun i _ j _ ne z hz => disjoint i j ne z hz)
  have four : List.finRange 4 = [0,1,2,3] := by decide
  simp only [four,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at partitionBound
  have size := A.size
  have top := h.orderUpper
  have inOne (i : Fin 4) : (bubble i).length≤10 := by
    rcases (show ∀ i : Fin 4, i=0∨i=1∨i=2∨i=3 by decide) i with rfl|rfl|rfl|rfl
    all_goals
      have a := bBig 0
      have b := bBig 1
      have c := bBig 2
      have e := bBig 3
      change 4+R.length=n at size
      omega
  have noSizeNine (i : Fin 4) (small : (bubble i).length=9) : (L i).length≤4 := by
    apply Nat.le_of_not_gt
    intro big
    let label (j : Fin 5) := inList (L i) (j.castLE (by omega))
    have labelIn (j : Fin 5) : label j∈L i := inList_mem _ _
    have ndL : (L i).Nodup := A.nodup.filter _
    have inj : Function.Injective label := fun j k e =>
      Fin.ext (congrArg (fun t : Fin (L i).length => t.val) (inList_injective _ ndL e))
    apply h.no_five_clique ⟨label,inj,?_⟩
    intro j k ne
    apply Classical.byContradiction
    intro missing
    have bx := within i (labelIn j)
    have by' := within i (labelIn k)
    have distinct : label j≠label k := fun e => ne (inj e)
    have bound := degree_count_of_bounded_cover (G:=G) (x:=label j) A.nodup
      (S:=((bubble i).erase (label j)).erase (label k)) (fun z hz e =>
        (List.mem_erase_of_ne (fun eq : z=label k => missing (eq ▸ e))).mpr
          ((List.mem_erase_of_ne (fun eq : z=label j => G.loopless _ (eq ▸ e))).mpr
            ((membership i z).mpr ⟨hz,.inr ⟨label j,labelIn j,e⟩⟩)))
    rw [List.length_erase_of_mem ((List.mem_erase_of_ne distinct.symm).mpr by'),
      List.length_erase_of_mem bx,small] at bound
    have deg := minimum_degree_nine h (label j)
    rw [A.degree_split] at deg
    have cap := simple (label j) ((memL i _).mp (labelIn j)).1
    change 9≤G.degreeIn R (label j)+G.degreeIn (labelList c) (label j) at deg
    change G.degreeIn R (label j)≤9-1-1 at bound
    omega
  have budget (i : Fin 4) : (L i).length + 50 ≤ 6 * (bubble i).length := by
    have lo := bBig i
    have hi := inOne i
    by_cases eq : (bubble i).length=9
    · have atMost := noSizeNine i eq
      omega
    · have ndL : (L i).Nodup := A.nodup.filter _
      have hle := ndL.length_le_of_subset (show L i⊆bubble i from fun _ e => within i e)
      omega
  have edges : A.cut G = (L 0).length+(L 1).length+(L 2).length+(L 3).length := by
    unfold AttachmentFrame.cut
    rw [cut_sum_comm]
    simp only [labelList,List.map_map,Function.comp_def,four,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    change G.degreeIn R (c 0) + (G.degreeIn R (c 1) + (G.degreeIn R (c 2) + G.degreeIn R (c 3))) = _
    rw [← lenL 0,← lenL 1,← lenL 2,← lenL 3]
    omega
  have p0 := budget 0
  have p1 := budget 1
  have p2 := budget 2
  have p3 := budget 3
  have own (x : Fin n) (hx : x∈labelList c) : G.degreeIn (labelList c) x≤3 := by
    simpa [labelList] using G.degreeIn_le_pred_length hx
  have internal := sum_bounded own
  rw [G.degree_sum,show (labelList c).length=4 by simp [labelList]] at internal
  have incident := CliqueProfiles.incident_floor h A (by decide)
  have cut := four_cut_floor ⟨n,by omega⟩ h.remaining_order
  change 33≤incidentFloor n 4 at cut
  change 4+R.length=n at size
  omega

private theorem triangle_layer_budget : ∀ n : Fin 42,
    (n.val=29 ∨ n.val=30 ∨ (32≤n.val ∧ n.val≤41)) →
    n.val-3 < earLayerLower n.val (n.val-3) 1 9 7 := by decide +kernel

/-- In the triangle case, a simple attachment has too many separated
layers unless an ear of length four through eight exists. -/
theorem triangle_has_ear_through_eight {G : Graph n} (h : MinimalDensityCounterexample G)
    {c : Fin 3→Fin n} (A : AttachmentFrame c)
    (clique : ∀ i j, i≠j → G.Adj (c i) (c j)) (noFour : ¬G.ContainsClique 4) :
    ∃ d, 2≤d ∧ d≤6 ∧ A.HasEarPath G d := by
  classical
  apply Classical.byContradiction
  intro absent
  have noPaths (d : Nat) (low : 2≤d) (hi : d≤8) : ¬A.HasEarPath G d := by
    if small : d≤6 then exact fun e => absent ⟨d,low,small,e⟩
    else exact no_long_clique_ear A clique h.restrictions.noCycle (by omega) hi
  obtain ⟨_,unique,off⟩ := simple_attachments_of_no_ears h A (.inl rfl) clique noFour noPaths
  let Y := A.out.filter (fun x => decide (G.Adj (c 0) x))
  have ylen : Y.length=G.degreeIn A.out (c 0) := by simp [Y,Graph.degreeIn,List.countP_eq_length_filter]
  have start : 7≤Y.length := by
    have coreDegree : G.degreeIn (labelList c) (c 0)≤2 := by
      simpa [labelList] using G.degreeIn_le_pred_length
        (xs:=labelList c) (x:=c 0) (List.mem_map.mpr ⟨0,List.mem_finRange _,rfl⟩)
    have d := minimum_degree_nine h (c 0)
    rw [A.degree_split] at d
    omega
  let fixed (i : Fin 3) := i==0
  have room := earLayerRoom h A fixed ⟨1,by decide⟩ Y
    (fun _ e => (List.mem_filter.mp e).1) (A.nodup.filter _)
    7 8 (by decide) start (fun d dd x reach i no e => by
      obtain ⟨y,hy,l,ld,P,loc⟩ := reach
      obtain ⟨yr,near⟩ := List.mem_filter.mp hy
      have ya := G.symmetric (of_decide_eq_true near)
      have ne : (0:Fin 3)≠i := fun eq => by subst i; contradiction
      have xr := P.last ▸ loc (Fin.last l)
      by_cases small : l≤1
      · rcases (show l=0∨l=1 by omega) with rfl|rfl
        · have eq : y=x := P.first.symm.trans P.last
          exact ne (unique y yr 0 i ya (eq ▸ e))
        · have edge := P.consecutive 0
          change G.Adj (P.vertex (0:Fin 2)) (P.vertex (1:Fin 2)) at edge
          have first : P.vertex (0:Fin 2)=y := P.first
          have last : P.vertex (1:Fin 2)=x := P.last
          rw [first,last] at edge
          have xy := edge
          exact off y x yr xr 0 i ne ya e xy
      · exact noPaths l (by omega) (by omega) ⟨y,x,0,i,ne,ya,e,P,loc⟩)
  have fixedCount : (List.finRange 3).countP fixed=1 := by decide
  rw [fixedCount] at room
  have top := h.orderUpper
  exact (Nat.not_lt_of_ge room) (triangle_layer_budget ⟨n,by omega⟩ h.remaining_order)

#print axioms fourClique_has_ear_through_seven
#print axioms triangle_has_ear_through_eight

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9 CliqueProfiles SixEarExtension

/-- Prescribed edges of the anchors and the spine, before any optional
chords or exterior attachments. -/
private def spineEdge {q spine : Nat} (a b : Fin q) (i j : Fin (q+spine)) : Bool :=
  Fin.addCases (m:=q) (n:=spine) (motive:=fun _ => Bool)
    (fun x => Fin.addCases (m:=q) (n:=spine) (motive:=fun _ => Bool)
      (fun _ => false) (fun y => decide ((x=a ∧ y.val=0) ∨ (x=b ∧ y.val+1=spine))) j)
    (fun x => Fin.addCases (m:=q) (n:=spine) (motive:=fun _ => Bool)
      (fun y => decide ((y=a ∧ x.val=0) ∨ (y=b ∧ x.val+1=spine)))
      (fun y => decide (x.val+1=y.val ∨ y.val+1=x.val)) j) i

private def pathWord (labels : List Nat) : Nat :=
  labels.foldr (fun i w => 16*w+i+1) 0

def earLengthRange (spine distance : Nat) : Prop :=
  (spine=3 ∧ 1≤distance ∧ distance≤5) ∨
  (spine=4 ∧ 2≤distance ∧ distance≤4) ∨
  (spine=5 ∧ 2≤distance ∧ distance≤3)

private instance (spine distance : Nat) : Decidable (earLengthRange spine distance) := by
  unfold earLengthRange
  infer_instance

private def detourWord {q spine : Nat} (a b : Fin q) (i : Fin (q+spine))
    (distance : Nat) : Nat :=
  let centre := spine/2
  let pass := (List.range (distance+1)).map (q+spine+·)
  let arc (first last : Nat) := (List.range (last+1-first)).map (fun j => q+first+j)
  let labels :=
    if i.val<q then
      if i.val=a.val then b.val::(arc centre (spine-1)).reverse++pass++[i.val]
      else a.val::arc 0 centre++pass++[i.val]
    else
      let j := i.val-q
      if j<centre then a.val::arc 0 j++pass.reverse++arc centre (spine-1)++[b.val]
      else a.val::arc 0 centre++pass++arc j (spine-1)++[b.val]
  pathWord labels

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem detourChecked : ∀ (q : Fin 5) (spine distance : Fin 6),
    (q.val=3 ∨ q.val=4) → (allowed : earLengthRange spine.val distance.val) →
    ∀ (a b : Fin q.val) (i : Fin (q.val+spine.val)), a≠b → i.val ≠ q.val + spine.val/2 →
    checkedEarWordFor (k:=q.val) (by omega) spine.val 8
      (extendedEdgesFor (spineEdge (spine:=spine.val) a b) distance.val
        [⟨q.val+spine.val/2,by
          have x : 0<spine.val := by rcases allowed with ⟨eq,_⟩|⟨eq,_⟩|⟨eq,_⟩ <;> omega
          omega⟩] [i])
      (detourWord a b i distance.val)=true := by decide +kernel

private theorem spine_preserved {G : Graph n} {q d : Nat} {c : Fin q→Fin n}
    {u w : Fin n} (P : G.SimplePath d u w) {a b : Fin q}
    (atU : G.Adj (P.vertex 0) (c a))
    (atW : G.Adj (P.vertex (Fin.last d)) (c b)) :
    ∀ i j, spineEdge (spine:=d+1) a b i j=true →
      G.Adj (glueLabels c P.vertex i) (glueLabels c P.vertex j) := by
  have ends (i : Fin q) (j : Fin (d+1))
      (near : (i=a ∧ j.val=0) ∨ (i=b ∧ j.val+1=d+1)) : G.Adj (P.vertex j) (c i) := by
    rcases near with ⟨rfl,start⟩|⟨rfl,last⟩
    · rw [show j=0 from Fin.ext start]
      exact atU
    · rw [show j=Fin.last d from Fin.ext (by simp; omega)]
      exact atW
  have step (i j : Fin (d+1)) (next : i.val+1=j.val) : G.Adj (P.vertex i) (P.vertex j) := by
    let a : Fin d := ⟨i.val,by have := j.isLt; omega⟩
    have e : a.castSucc=i := Fin.ext rfl
    have f : a.succ=j := Fin.ext next
    exact e ▸ f ▸ P.consecutive a
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [spineEdge,glueLabels,Fin.addCases_left,Fin.addCases_right]
  · intro trivial
    contradiction
  · exact fun e => G.symmetric (ends _ _ (of_decide_eq_true e))
  · exact fun e => ends _ _ (of_decide_eq_true e)
  · intro e
    rcases of_decide_eq_true e with r|r
    · exact step _ _ r
    · exact G.symmetric (step _ _ r)

theorem detour_excludes_contact {G : Graph n} {q d : Nat} {c : Fin q→Fin n}
    {u w : Fin n} (P : G.SimplePath d u w)
    (F : AttachmentFrame (glueLabels c P.vertex)) {a b : Fin q}
    (wq : q=3 ∨ q=4) (atU : G.Adj (P.vertex 0) (c a))
    (atW : G.Adj (P.vertex (Fin.last d)) (c b)) (ab : a≠b)
    (absent : NoEarAtLengths G c (d+1) 8)
    {x y : Fin n} {distance : Nat} (allowed : earLengthRange (d+1) distance)
    (T : G.HasPathIn distance y x F.out) {i : Fin (q+(d+1))}
    (offCentre : i.val≠q+((d+1)/2))
    (fromY : G.Adj y (P.vertex ⟨(d+1)/2,by omega⟩))
    (fromX : G.Adj x (glueLabels c P.vertex i)) : False := by
  obtain ⟨R,loc⟩ := T
  let f := glueLabels c P.vertex
  let j : Fin (q+(d+1)) := ⟨q+(d+1)/2,by omega⟩
  have jy : G.Adj y (f j) := by
    rw [show j=Fin.natAdd q (⟨(d+1)/2,by omega⟩ : Fin (d+1)) from Fin.ext rfl]
    simpa only [f,glueLabels,Fin.addCases_right] using fromY
  have qs : q<5 := by rcases wq with rfl|rfl <;> decide
  have ds : d+1<6 := by rcases allowed with a|a|a <;> omega
  have ls : distance<6 := by rcases allowed with a|a|a <;> omega
  let E := spineEdge (spine:=d+1) a b
  have yes := detourChecked ⟨q,qs⟩ ⟨d+1,ds⟩ ⟨distance,ls⟩ wq allowed a b i ab offCentre
  have keep := extendLabel_preserveFor R E (spine_preserved P atU atW) [j] [i]
    (fun v hv => (List.mem_singleton.mp hv).symm ▸ jy)
    (fun v hv => (List.mem_singleton.mp hv).symm ▸ fromX)
  apply checkedEarWordFor_sound (by omega : q≤q+(d+1)+(distance+1)) (d+1) 8 (extendLabelFor f R)
    (extendLabel_injectiveFor F R loc) _ keep _ yes
  have left (i : Fin q) :
      i.castLE (by omega : q≤q+(d+1)+(distance+1)) =
        (i.castAdd (d+1)).castAdd (distance+1) := Fin.ext rfl
  simpa only [left,extendLabelFor,Fin.addCases_left,f,glueLabels] using absent


private theorem short_layer_budget : ∀ (n : Fin 42) (q : Fin 5) (d : Fin 4),
    (n.val=29 ∨ n.val=30 ∨ (32≤n.val ∧ n.val≤41)) →
    (q.val=3 ∨ q.val=4) → (d.val=2 ∨ d.val=3) →
    let m := q.val+(d.val+1)
    n.val-m < earLayerLower n.val (n.val-m) 1 (8-d.val) 1 := by
  decide +kernel

def middleSpine (d : Nat) : Fin (d+1) := ⟨(d+1)/2,by omega⟩

/-- With the two short attachment tests in place, the exact separator
bounds exclude a four- or five-edge ear of a triangle or four-clique. -/
theorem two_step_ear_impossible {G : Graph n} (h : MinimalDensityCounterexample G)
    {q d : Nat} {c : Fin q→Fin n} {u w : Fin n} (P : G.SimplePath d u w)
    (F : AttachmentFrame (glueLabels c P.vertex)) {a b : Fin q}
    (wq : q=3 ∨ q=4) (wd : d=2 ∨ d=3)
    (atU : G.Adj (P.vertex 0) (c a))
    (atW : G.Adj (P.vertex (Fin.last d)) (c b)) (ab : a≠b)
    (absent : NoEarAtLengths G c (d+1) 8)
    (first : ∀ x∈F.out, G.Adj x (P.vertex (middleSpine d)) →
      ∀ i : Fin (q+(d+1)), i.val≠q+(d+1)/2 → ¬G.Adj x (glueLabels c P.vertex i))
    (second : ∀ x∈F.out, G.Adj x (P.vertex (middleSpine d)) →
      ∀ y∈F.out, G.Adj x y →
      ∀ i : Fin (q+(d+1)), i.val≠q+(d+1)/2 → ¬G.Adj y (glueLabels c P.vertex i)) :
    False := by
  classical
  let m := q+(d+1)
  let f := glueLabels c P.vertex
  let v := P.vertex (middleSpine d)
  let fixed (i : Fin m) : Bool := decide (i.val=q+(d+1)/2)
  have count : (List.finRange m).countP fixed=1 := by
    rcases wq with rfl|rfl <;> rcases wd with rfl|rfl <;> decide
  have someOther : ∃ i : Fin m, fixed i=false := by
    have pq : 0<q := by rcases wq with z|z <;> omega
    exact ⟨⟨0,by omega⟩,decide_eq_false (by simp; omega)⟩
  let Y := F.out.filter (fun x => decide (G.Adj x v))
  have ym (x : Fin n) : x∈Y ↔ x∈F.out ∧ G.Adj x v := by simp [Y]
  have room : 1≤Y.length := by
    have pos := minimum_degree_nine h v
    rw [F.degree_split] at pos
    change 9≤G.degreeIn F.out v+G.degreeIn (labelList f) v at pos
    have cv : v∈labelList f := List.mem_map.mpr ⟨Fin.natAdd q (middleSpine d),
      List.mem_finRange _,by simp [f,v,glueLabels,Fin.addCases_right]⟩
    have small := G.degreeIn_le_pred_length cv
    have labelCount : (labelList f).length=q+(d+1) := by simp [labelList]
    rw [labelCount] at small
    have total : q+(d+1)≤8 := by rcases wq with z|z <;> rcases wd with s|s <;> omega
    obtain ⟨x,hx,adj,_⟩ := G.neighbour_outside_given_list F.nodup [] (x:=v) (by
      change 0<G.degreeIn F.out v
      omega)
    exact List.length_pos_of_mem ((ym x).mpr ⟨hx,G.symmetric adj⟩)
  have enough := earLayerRoom h F fixed someOther Y (fun x hx => ((ym x).mp hx).1)
    (F.nodup.filter _) 1 (7-d) (by decide) room (fun r rr x reached i other e => by
      obtain ⟨y,hy,l,le,T,inside⟩ := reached
      obtain ⟨yr,yv⟩ := (ym y).mp hy
      have ne : i.val≠q+(d+1)/2 := of_decide_eq_false other
      by_cases z : l=0
      · subst l
        have eq : y=x := T.first.symm.trans T.last
        exact first y yr yv i ne (eq ▸ e)
      by_cases one : l=1 ∧ d=3
      · obtain ⟨one,_⟩ := one
        subst l
        have near := T.consecutive 0
        change G.Adj (T.vertex (0:Fin 2)) (T.vertex (1:Fin 2)) at near
        have initial : T.vertex (0:Fin 2)=y := T.first
        have terminal : T.vertex (1:Fin 2)=x := T.last
        rw [initial,terminal] at near
        exact second y yr yv x (terminal ▸ inside 1) near i ne e
      have range : earLengthRange (d+1) l := by
        rcases wd with e|e
        · exact .inl ⟨by omega,by omega,by omega⟩
        · exact .inr (.inl ⟨by omega,by omega,by omega⟩)
      exact detour_excludes_contact P F wq atU atW ab absent range ⟨T,inside⟩ ne yv e)
  rw [count] at enough
  have top := h.orderUpper
  have qSmall : q<5 := by rcases wq with a|a <;> omega
  have dSmall : d<4 := by rcases wd with a|a <;> omega
  have impossible := short_layer_budget ⟨n,by omega⟩ ⟨q,qSmall⟩ ⟨d,dSmall⟩ h.remaining_order wq wd
  have stepCount : 7-d+1=8-d := by rcases wd with a|a <;> omega
  rw [stepCount] at enough
  exact Nat.not_lt_of_ge enough impossible

end RamseyC11
end

section
namespace RamseyC11.CliqueProfiles.Ear4Length4

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def seed0 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34430271807, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40823645490,
  0, 0, 0, 0, 0, 0, 0, 0, 40821356115,
  0, 0, 0, 0, 0, 0, 0, 0, 40821282420,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988182581, 0, 2556903733,
  0, 0, 0, 0, 0, 0, 0, 0, 2551456598,
  0, 0, 0, 0, 0, 0, 0, 0, 2556768583
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 56002977,
  0, 0, 0, 0, 2774657, 0, 2782849, 3500194, 56002978,
  0, 0, 0, 0, 3823233, 0, 3831425, 4679843, 74877347,
  0, 0, 0, 0, 4871809, 0, 4880001, 4884051, 78218835,
  4679073, 2774657, 3823233, 4871809, 0, 3516033, 75126401, 74865281, 3516801,
  0, 0, 0, 0, 3516033, 0, 4695681, 3500673, 56011137,
  3499937, 2782849, 3831425, 4880001, 75126401, 4695681, 0, 55999105, 4696449,
  3500193, 3500194, 4679843, 4884051, 74865281, 3500673, 55999105, 0, 0,
  56002977, 56002978, 74877347, 78218835, 3516801, 56011137, 4696449, 0, 0,
  0, 0, 0, 0, 74865569, 3500961, 55999393, 56003489, 896048033,
  0, 0, 0, 0, 44783233, 2799233, 44791425, 56003490, 0,
  0, 0, 0, 0, 61560449, 3847809, 61568641, 74877859, 0,
  0, 0, 0, 0, 78337665, 4896385, 78345857, 78349907, 0,
  74865329, 45766273, 62543489, 79320705, 0, 56276609, 1203394177, 3517313, 0,
  3500721, 2860673, 3909249, 4957825, 56338049, 0, 75212417, 56011649, 896186753,
  55999153, 45774465, 62551681, 79328897, 1202411137, 75150977, 0, 4696961, 0,
  56003249, 56003250, 74877619, 79332947, 3521153, 56015489, 4700801, 0, 0,
  896047793, 0, 0, 0, 0, 896248193, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 900449921, 0, 0, 0,
  0, 0, 0, 0, 902538881, 0, 1204528769, 0, 0,
  0, 0, 0, 0, 0, 1202439809
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed1 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34432368959, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40840422705,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40837084755,
  0, 0, 0, 0, 0, 0, 0, 0, 40837011060,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988247861, 0, 2556903733,
  0, 0, 0, 0, 0, 0, 0, 0, 2552501078,
  0, 0, 0, 0, 0, 0, 0, 0, 2556768583
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 56002977,
  0, 0, 0, 0, 4679074, 0, 3499938, 3500194, 56002978,
  0, 0, 0, 0, 3823234, 0, 3831426, 4679843, 74877347,
  0, 0, 0, 0, 4871810, 0, 4880002, 4884051, 78218835,
  4679073, 4679074, 3823234, 4871810, 0, 3516034, 75126402, 74865282, 3516802,
  0, 0, 0, 0, 3516034, 0, 4695682, 3500674, 56011138,
  3499937, 3499938, 3831426, 4880002, 75126402, 4695682, 0, 55999106, 4696450,
  3500193, 3500194, 4679843, 4884051, 74865282, 3500674, 55999106, 0, 0,
  56002977, 56002978, 74877347, 78218835, 3516802, 56011138, 4696450, 0, 0,
  0, 0, 0, 0, 74865569, 3500961, 55999393, 56003489, 0,
  0, 0, 0, 0, 74865570, 3500962, 55999394, 56003490, 896048034,
  0, 0, 0, 0, 61560450, 3847810, 61568642, 74877859, 0,
  0, 0, 0, 0, 78337666, 4896386, 78345858, 78349907, 0,
  74865329, 74865330, 62543490, 79320706, 0, 56276610, 1203394178, 3517314, 0,
  3500721, 3500722, 3909250, 4957826, 56338050, 0, 75212418, 56011650, 896186754,
  55999153, 55999154, 62551682, 79328898, 1202411138, 75150978, 0, 4696962, 0,
  56003249, 56003250, 74877619, 79332947, 3521154, 56015490, 4700802, 0, 0,
  0, 896047794, 0, 0, 0, 896248194, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 900449922, 0, 0, 0,
  0, 0, 0, 0, 902538882, 0, 1204528770, 0, 0,
  0, 0, 0, 0, 0, 1202439810
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed2 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34436563263, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40858186785,
  0, 0, 0, 0, 0, 0, 0, 0, 40858186770,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1948334181, 0, 2556903733,
  0, 0, 0, 0, 0, 0, 0, 0, 2553418870,
  0, 0, 0, 0, 0, 0, 0, 0, 2556768583
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 56002977,
  0, 0, 0, 0, 4679074, 0, 3499938, 3500194, 56002978,
  0, 0, 0, 0, 4679075, 0, 0, 4679843, 74877347,
  0, 0, 0, 0, 4871811, 0, 4879955, 4884051, 78218835,
  4679073, 4679074, 4679075, 4871811, 0, 4680275, 75126403, 74877523, 1198037587,
  0, 0, 0, 0, 4680275, 0, 4695635, 4680323, 74885507,
  3499937, 3499938, 0, 4879955, 75126403, 4695635, 0, 75138643, 1202292307,
  3500193, 3500194, 4679843, 4884051, 74877523, 4680323, 75138643, 0, 0,
  56002977, 56002978, 74877347, 78218835, 1198037587, 74885507, 1202292307, 0, 0,
  0, 0, 0, 0, 74865569, 3500961, 55999393, 56003489, 0,
  0, 0, 0, 0, 74865570, 3500962, 55999394, 56003490, 0,
  0, 0, 0, 0, 74865571, 4680611, 0, 74877859, 1198037923,
  0, 0, 0, 0, 78337667, 4896339, 78345811, 78349907, 1253672531,
  74865329, 74865330, 74865331, 79320707, 0, 74889811, 4700755, 1198045779, 0,
  3500721, 3500722, 4680371, 4957779, 74885971, 0, 75212371, 74886019, 1198176643,
  55999153, 55999154, 0, 79328851, 4696915, 75150931, 0, 1202423379, 0,
  56003249, 56003250, 74877619, 79332947, 1198041939, 74889859, 1203406419, 0, 0,
  0, 0, 1198037683, 1269401171, 0, 1198238083, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307923, 0, 0, 0,
  0, 0, 0, 0, 1198177363, 0, 1204528723, 0, 0,
  0, 0, 0, 0, 0, 1202439763
]⟩
  edges := 16
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed3 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444951871, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052705,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052690,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988370741, 0, 2556903733,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467158,
  0, 0, 0, 0, 0, 0, 0, 0, 2556768583
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 56002977,
  0, 0, 0, 0, 4679074, 0, 3499938, 3500194, 56002978,
  0, 0, 0, 0, 4679075, 0, 4745123, 4679843, 74877347,
  0, 0, 0, 0, 0, 0, 4879955, 4884051, 78218835,
  4679073, 4679074, 4679075, 0, 0, 4680275, 75922003, 74877523, 4758099,
  0, 0, 0, 0, 4680275, 0, 4695635, 4761171, 76129875,
  3499937, 3499938, 4745123, 4879955, 75922003, 4695635, 0, 76183123, 1218082387,
  3500193, 3500194, 4679843, 4884051, 74877523, 4761171, 76183123, 0, 0,
  56002977, 56002978, 74877347, 78218835, 4758099, 76129875, 1218082387, 0, 0,
  0, 0, 0, 0, 74865569, 3500961, 55999393, 56003489, 0,
  0, 0, 0, 0, 74865570, 3500962, 55999394, 56003490, 0,
  0, 0, 0, 0, 74865571, 4680611, 75922339, 74877859, 4758435,
  0, 0, 0, 0, 0, 4896339, 78345811, 78349907, 1253672531,
  74865329, 74865330, 74865331, 0, 0, 74889811, 4700755, 4766291, 0,
  3500721, 3500722, 4680371, 4957779, 74885971, 0, 75212371, 76260947, 1218160211,
  55999153, 55999154, 75922099, 79328851, 4696915, 75150931, 0, 1220179539, 0,
  56003249, 56003250, 74877619, 79332947, 4762451, 76199507, 1219196499, 0, 0,
  0, 0, 4758195, 1269401171, 0, 1218098771, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307923, 0, 0, 0,
  0, 0, 0, 0, 1198177363, 0, 1204528723, 0, 0,
  0, 0, 0, 0, 0, 1202439763
]⟩
  edges := 16
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed4 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34430271679, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40822404690,
  0, 0, 0, 0, 0, 0, 0, 0, 40823645475,
  0, 0, 0, 0, 0, 0, 0, 0, 40822265460,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467365,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908239175,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988182821, 0, 2556903717,
  0, 0, 0, 0, 0, 0, 0, 0, 2551460438,
  0, 0, 0, 0, 0, 0, 0, 0, 2556764487
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2451361, 2451617, 39225761,
  0, 0, 0, 0, 2774657, 0, 2782849, 4679842, 74877346,
  0, 0, 0, 0, 3823233, 0, 3831425, 3835474, 61441618,
  0, 0, 0, 0, 4871809, 0, 4880001, 4884050, 78218834,
  4679073, 2774657, 3823233, 4871809, 0, 2467457, 75126401, 74865281, 2468225,
  0, 0, 0, 0, 2467457, 0, 4695681, 2452097, 39233921,
  2451361, 2782849, 3831425, 4880001, 75126401, 4695681, 0, 39221889, 4696449,
  2451617, 4679842, 3835474, 4884050, 74865281, 2452097, 39221889, 0, 0,
  39225761, 74877346, 61441618, 78218834, 2468225, 39233921, 4696449, 0, 0,
  0, 0, 0, 0, 74865569, 2452385, 39222177, 39226273, 627612577,
  0, 0, 0, 0, 44783233, 2799233, 44791425, 74877858, 0,
  0, 0, 0, 0, 61560449, 3847809, 61568641, 61572690, 0,
  0, 0, 0, 0, 78337665, 4896385, 78345857, 78349906, 0,
  74865329, 45766273, 62543489, 79320705, 0, 39499393, 1203394177, 2468737, 0,
  2452145, 2860673, 3909249, 4957825, 39560833, 0, 75212417, 39234433, 627751297,
  39221937, 45774465, 62551681, 79328897, 1202411137, 75150977, 0, 4696961, 0,
  39226033, 74877618, 62555730, 79332946, 2472577, 39238273, 4700801, 0, 0,
  627612337, 0, 0, 0, 0, 627812737, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 632014465, 0, 0, 0,
  0, 0, 0, 0, 634103425, 0, 1204528769, 0, 0,
  0, 0, 0, 0, 0, 1202439809
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed5 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34430272063, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40822261605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40822261095,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988178501, 0, 2551334757,
  0, 0, 0, 0, 0, 0, 0, 0, 2551391318,
  0, 0, 0, 0, 0, 0, 0, 0, 2551334247
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 4548513, 4548769, 72780193,
  0, 0, 0, 0, 2774657, 0, 2782849, 4548770, 72780194,
  0, 0, 0, 0, 3823233, 0, 3831425, 4548771, 72780195,
  0, 0, 0, 0, 4871809, 0, 4880001, 0, 0,
  4679073, 2774657, 3823233, 4871809, 0, 4564609, 75126401, 74865281, 4565377,
  0, 0, 0, 0, 4564609, 0, 4695681, 4549249, 72788353,
  4548513, 2782849, 3831425, 4880001, 75126401, 4695681, 0, 72776321, 4696449,
  4548769, 4548770, 4548771, 0, 74865281, 4549249, 72776321, 0, 0,
  72780193, 72780194, 72780195, 0, 4565377, 72788353, 4696449, 0, 0,
  0, 0, 0, 0, 74865569, 4549537, 72776609, 72780705, 1164483489,
  0, 0, 0, 0, 44783233, 2799233, 44791425, 72780706, 2800001,
  0, 0, 0, 0, 61560449, 3847809, 61568641, 72780707, 3848577,
  0, 0, 0, 0, 78337665, 4896385, 78345857, 0, 4897153,
  74865329, 45766273, 62543489, 79320705, 0, 73053825, 1203394177, 4565889, 0,
  4549297, 2860673, 3909249, 4957825, 73115265, 0, 75212417, 72788865, 1164622209,
  72776369, 45774465, 62551681, 79328897, 1202411137, 75150977, 0, 4696961, 0,
  72780465, 72780466, 72780467, 0, 4569729, 72792705, 4700801, 0, 0,
  1164483249, 2861441, 3910017, 4958593, 0, 1164683649, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168885377, 0, 0, 0,
  0, 0, 0, 0, 1170974337, 0, 1204528769, 0, 0,
  0, 0, 0, 0, 0, 1202439809
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed6 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34432372927, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409555,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467365,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908239175,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1947428901, 0, 2556641573,
  0, 0, 0, 0, 0, 0, 0, 0, 2552435830,
  0, 0, 0, 0, 0, 0, 0, 0, 2556633415
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2451361, 2451617, 3574177,
  0, 0, 0, 0, 4679074, 0, 0, 4679842, 3574178,
  0, 0, 0, 0, 3823234, 0, 3831378, 3835474, 61441618,
  0, 0, 0, 0, 4871810, 0, 4879954, 4884050, 78218834,
  4679073, 4679074, 3823234, 4871810, 0, 4680274, 3570258, 3574354, 57186898,
  0, 0, 0, 0, 4680274, 0, 4695634, 4680322, 3582338,
  2451361, 0, 3831378, 4879954, 3570258, 4695634, 0, 75138642, 1202292306,
  2451617, 4679842, 3835474, 4884050, 3574354, 4680322, 75138642, 0, 0,
  3574177, 3574178, 61441618, 78218834, 57186898, 3582338, 1202292306, 0, 0,
  0, 0, 0, 0, 3562401, 2452385, 3570593, 3574689, 0,
  0, 0, 0, 0, 3562402, 4680610, 3570594, 3574690, 57187234,
  0, 0, 0, 0, 61560450, 3847762, 61568594, 61572690, 0,
  0, 0, 0, 0, 78337666, 4896338, 78345810, 78349906, 1253672530,
  3562161, 3562162, 62543490, 79320706, 0, 3586642, 4700754, 57195090, 0,
  2452145, 4680370, 3909202, 4957778, 3582802, 0, 75212370, 3582850, 57325954,
  3570353, 3570354, 62551634, 79328850, 4696914, 75150930, 0, 1202423378, 0,
  3574449, 3574450, 62555730, 79332946, 57191250, 3586690, 1203406418, 0, 0,
  0, 57186994, 0, 1269401170, 0, 57387394, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 57457234, 0, 0, 0,
  0, 0, 0, 0, 57326674, 0, 1204528722, 0, 0,
  0, 0, 0, 0, 0, 1202439762
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed7 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34432368831, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409555,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467365,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908239175,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1949378661, 0, 2556903717,
  0, 0, 0, 0, 0, 0, 0, 0, 2552435830,
  0, 0, 0, 0, 0, 0, 0, 0, 2556764487
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2451361, 2451617, 39225761,
  0, 0, 0, 0, 4679074, 0, 0, 4679842, 74877346,
  0, 0, 0, 0, 3823234, 0, 3831378, 3835474, 61441618,
  0, 0, 0, 0, 4871810, 0, 4879954, 4884050, 78218834,
  4679073, 4679074, 3823234, 4871810, 0, 4680274, 75126402, 74877522, 1198037586,
  0, 0, 0, 0, 4680274, 0, 4695634, 4680322, 74885506,
  2451361, 0, 3831378, 4879954, 75126402, 4695634, 0, 75138642, 1202292306,
  2451617, 4679842, 3835474, 4884050, 74877522, 4680322, 75138642, 0, 0,
  39225761, 74877346, 61441618, 78218834, 1198037586, 74885506, 1202292306, 0, 0,
  0, 0, 0, 0, 74865569, 2452385, 39222177, 39226273, 0,
  0, 0, 0, 0, 74865570, 4680610, 0, 74877858, 1198037922,
  0, 0, 0, 0, 61560450, 3847762, 61568594, 61572690, 0,
  0, 0, 0, 0, 78337666, 4896338, 78345810, 78349906, 1253672530,
  74865329, 74865330, 62543490, 79320706, 0, 74889810, 4700754, 1198045778, 0,
  2452145, 4680370, 3909202, 4957778, 74885970, 0, 75212370, 74886018, 1198176642,
  39221937, 0, 62551634, 79328850, 4696914, 75150930, 0, 1202423378, 0,
  39226033, 74877618, 62555730, 79332946, 1198041938, 74889858, 1203406418, 0, 0,
  0, 1198037682, 0, 1269401170, 0, 1198238082, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307922, 0, 0, 0,
  0, 0, 0, 0, 1198177362, 0, 1204528722, 0, 0,
  0, 0, 0, 0, 0, 1202439762
]⟩
  edges := 16
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed8 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34432369215, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40838973285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40838972775,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988243781, 0, 2552317797,
  0, 0, 0, 0, 0, 0, 0, 0, 2552435798,
  0, 0, 0, 0, 0, 0, 0, 0, 2552317287
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 4548513, 4548769, 72780193,
  0, 0, 0, 0, 4679074, 0, 4548514, 4548770, 72780194,
  0, 0, 0, 0, 3823234, 0, 3831426, 4548771, 72780195,
  0, 0, 0, 0, 4871810, 0, 4880002, 0, 0,
  4679073, 4679074, 3823234, 4871810, 0, 4564610, 75126402, 74865282, 4565378,
  0, 0, 0, 0, 4564610, 0, 4695682, 4549250, 72788354,
  4548513, 4548514, 3831426, 4880002, 75126402, 4695682, 0, 72776322, 4696450,
  4548769, 4548770, 4548771, 0, 74865282, 4549250, 72776322, 0, 0,
  72780193, 72780194, 72780195, 0, 4565378, 72788354, 4696450, 0, 0,
  0, 0, 0, 0, 74865569, 4549537, 72776609, 72780705, 2661281,
  0, 0, 0, 0, 74865570, 4549538, 72776610, 72780706, 1164483490,
  0, 0, 0, 0, 61560450, 3847810, 61568642, 72780707, 3848578,
  0, 0, 0, 0, 78337666, 4896386, 78345858, 0, 4897154,
  74865329, 74865330, 62543490, 79320706, 0, 73053826, 1203394178, 4565890, 0,
  4549297, 4549298, 3909250, 4957826, 73115266, 0, 75212418, 72788866, 1164622210,
  72776369, 72776370, 62551682, 79328898, 1202411138, 75150978, 0, 4696962, 0,
  72780465, 72780466, 72780467, 0, 4569730, 72792706, 4700802, 0, 0,
  2661041, 1164483250, 3910018, 4958594, 0, 1164683650, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168885378, 0, 0, 0,
  0, 0, 0, 0, 1170974338, 0, 1204528770, 0, 0,
  0, 0, 0, 0, 0, 1202439810
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed9 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34436563135, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40857199905,
  0, 0, 0, 0, 0, 0, 0, 0, 40853861970,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40853722740,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467365,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908239175,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988313381, 0, 2556903717,
  0, 0, 0, 0, 0, 0, 0, 0, 2553549398,
  0, 0, 0, 0, 0, 0, 0, 0, 2556764487
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2451361, 2451617, 39225761,
  0, 0, 0, 0, 4679074, 0, 3696546, 4679842, 74877346,
  0, 0, 0, 0, 4679075, 0, 3831378, 3835474, 61441618,
  0, 0, 0, 0, 4871811, 0, 4879954, 4884050, 78218834,
  4679073, 4679074, 4679075, 4871811, 0, 4680274, 59144786, 74877522, 3709522,
  0, 0, 0, 0, 4680274, 0, 4695634, 3712594, 59352658,
  2451361, 3696546, 3831378, 4879954, 59144786, 4695634, 0, 59405906, 949646930,
  2451617, 4679842, 3835474, 4884050, 74877522, 3712594, 59405906, 0, 0,
  39225761, 74877346, 61441618, 78218834, 3709522, 59352658, 949646930, 0, 0,
  0, 0, 0, 0, 74865569, 2452385, 39222177, 39226273, 0,
  0, 0, 0, 0, 74865570, 4680610, 59145122, 74877858, 0,
  0, 0, 0, 0, 74865571, 3847762, 61568594, 61572690, 985237074,
  0, 0, 0, 0, 78337667, 4896338, 78345810, 78349906, 0,
  74865329, 74865330, 74865331, 79320707, 0, 74889810, 4700754, 3717714, 0,
  2452145, 4680370, 3909202, 4957778, 74885970, 0, 75212370, 59483730, 949724754,
  39221937, 59144882, 62551634, 79328850, 4696914, 75150930, 0, 951744082, 0,
  39226033, 74877618, 62555730, 79332946, 3713874, 59422290, 950761042, 0, 0,
  0, 0, 1000965714, 0, 0, 949663314, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307922, 0, 0, 0,
  0, 0, 0, 0, 1198177362, 0, 1204528722, 0, 0,
  0, 0, 0, 0, 0, 1202439762
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed10 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34436563519, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40854701925,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40854701415,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988305221, 0, 2553366373,
  0, 0, 0, 0, 0, 0, 0, 0, 2553418838,
  0, 0, 0, 0, 0, 0, 0, 0, 2553365863
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 4548513, 4548769, 72780193,
  0, 0, 0, 0, 4679074, 0, 4548514, 4548770, 72780194,
  0, 0, 0, 0, 4679075, 0, 4548515, 4548771, 72780195,
  0, 0, 0, 0, 4871811, 0, 4880003, 0, 0,
  4679073, 4679074, 4679075, 4871811, 0, 4564611, 75126403, 74865283, 4565379,
  0, 0, 0, 0, 4564611, 0, 4695683, 4549251, 72788355,
  4548513, 4548514, 4548515, 4880003, 75126403, 4695683, 0, 72776323, 4696451,
  4548769, 4548770, 4548771, 0, 74865283, 4549251, 72776323, 0, 0,
  72780193, 72780194, 72780195, 0, 4565379, 72788355, 4696451, 0, 0,
  0, 0, 0, 0, 74865569, 4549537, 72776609, 72780705, 3709857,
  0, 0, 0, 0, 74865570, 4549538, 72776610, 72780706, 3709858,
  0, 0, 0, 0, 74865571, 4549539, 72776611, 72780707, 1164483491,
  0, 0, 0, 0, 78337667, 4896387, 78345859, 0, 4897155,
  74865329, 74865330, 74865331, 79320707, 0, 73053827, 1203394179, 4565891, 0,
  4549297, 4549298, 4549299, 4957827, 73115267, 0, 75212419, 72788867, 1164622211,
  72776369, 72776370, 72776371, 79328899, 1202411139, 75150979, 0, 4696963, 0,
  72780465, 72780466, 72780467, 0, 4569731, 72792707, 4700803, 0, 0,
  3709617, 3709618, 1164483251, 4958595, 0, 1164683651, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168885379, 0, 0, 0,
  0, 0, 0, 0, 1170974339, 0, 1204528771, 0, 0,
  0, 0, 0, 0, 0, 1202439811
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed11 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34436571455, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40858186785,
  0, 0, 0, 0, 0, 0, 0, 0, 40858186770,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1948334181, 0, 2556698933,
  0, 0, 0, 0, 0, 0, 0, 0, 2553418870,
  0, 0, 0, 0, 0, 0, 0, 0, 2556768583
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 4622753,
  0, 0, 0, 0, 4679074, 0, 3499938, 3500194, 4622754,
  0, 0, 0, 0, 4679075, 0, 0, 4679843, 4622755,
  0, 0, 0, 0, 4871811, 0, 4879955, 4884051, 78218835,
  4679073, 4679074, 4679075, 4871811, 0, 4680275, 4618835, 4622931, 73964115,
  0, 0, 0, 0, 4680275, 0, 4695635, 4680323, 4630915,
  3499937, 3499938, 0, 4879955, 4618835, 4695635, 0, 75138643, 1202292307,
  3500193, 3500194, 4679843, 4884051, 4622931, 4680323, 75138643, 0, 0,
  4622753, 4622754, 4622755, 78218835, 73964115, 4630915, 1202292307, 0, 0,
  0, 0, 0, 0, 4610977, 3500961, 4619169, 4623265, 0,
  0, 0, 0, 0, 4610978, 3500962, 4619170, 4623266, 0,
  0, 0, 0, 0, 4610979, 4680611, 4619171, 4623267, 73964451,
  0, 0, 0, 0, 78337667, 4896339, 78345811, 78349907, 1253672531,
  4610737, 4610738, 4610739, 79320707, 0, 4635219, 4700755, 73972307, 0,
  3500721, 3500722, 4680371, 4957779, 4631379, 0, 75212371, 4631427, 74103171,
  4618929, 4618930, 4618931, 79328851, 4696915, 75150931, 0, 1202423379, 0,
  4623025, 4623026, 4623027, 79332947, 73968467, 4635267, 1203406419, 0, 0,
  0, 0, 73964211, 1269401171, 0, 74164611, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74234451, 0, 0, 0,
  0, 0, 0, 0, 74103891, 0, 1204528723, 0, 0,
  0, 0, 0, 0, 0, 1202439763
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed12 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444955839, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052465,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052435,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467365,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908239175,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988374821, 0, 2556641573,
  0, 0, 0, 0, 0, 0, 0, 0, 2554532438,
  0, 0, 0, 0, 0, 0, 0, 0, 2556633415
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2451361, 2451617, 3574177,
  0, 0, 0, 0, 4679074, 0, 4745122, 4679842, 3574178,
  0, 0, 0, 0, 4679075, 0, 3831378, 3835474, 61441618,
  0, 0, 0, 0, 0, 0, 4879954, 4884050, 78218834,
  4679073, 4679074, 4679075, 0, 0, 4680274, 3570258, 3574354, 4758098,
  0, 0, 0, 0, 4680274, 0, 4695634, 4761170, 76129874,
  2451361, 4745122, 3831378, 4879954, 3570258, 4695634, 0, 76183122, 1218082386,
  2451617, 4679842, 3835474, 4884050, 3574354, 4761170, 76183122, 0, 0,
  3574177, 3574178, 61441618, 78218834, 4758098, 76129874, 1218082386, 0, 0,
  0, 0, 0, 0, 3562401, 2452385, 3570593, 3574689, 0,
  0, 0, 0, 0, 3562402, 4680610, 3570594, 3574690, 4758434,
  0, 0, 0, 0, 74865571, 3847762, 61568594, 61572690, 0,
  0, 0, 0, 0, 4896099, 4896338, 78345810, 78349906, 1253672530,
  3562161, 3562162, 74865331, 4957539, 0, 3586642, 4700754, 4766290, 0,
  2452145, 4680370, 3909202, 4957778, 3582802, 0, 75212370, 76260946, 1218160210,
  3570353, 3570354, 62551634, 79328850, 4696914, 75150930, 0, 1220179538, 0,
  3574449, 3574450, 62555730, 79332946, 4762450, 76199506, 1219196498, 0, 0,
  0, 4758194, 0, 1269401170, 0, 1218098770, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 57457234, 0, 0, 0,
  0, 0, 0, 0, 57326674, 0, 1204528722, 0, 0,
  0, 0, 0, 0, 0, 1202439762
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed13 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444955967, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052705,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052690,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988370741, 0, 2556903733,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467158,
  0, 0, 0, 0, 0, 0, 0, 0, 2556633415
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 3574177,
  0, 0, 0, 0, 4679074, 0, 3499938, 3500194, 3574178,
  0, 0, 0, 0, 4679075, 0, 4745123, 4679843, 74877347,
  0, 0, 0, 0, 0, 0, 4879955, 4884051, 78218835,
  4679073, 4679074, 4679075, 0, 0, 4680275, 75922003, 74877523, 4758099,
  0, 0, 0, 0, 4680275, 0, 4695635, 4761171, 76129875,
  3499937, 3499938, 4745123, 4879955, 75922003, 4695635, 0, 76183123, 1218082387,
  3500193, 3500194, 4679843, 4884051, 74877523, 4761171, 76183123, 0, 0,
  3574177, 3574178, 74877347, 78218835, 4758099, 76129875, 1218082387, 0, 0,
  0, 0, 0, 0, 3562401, 3500961, 3570593, 3574689, 0,
  0, 0, 0, 0, 3562402, 3500962, 3570594, 3574690, 0,
  0, 0, 0, 0, 74865571, 4680611, 75922339, 74877859, 4758435,
  0, 0, 0, 0, 4896099, 4896339, 78345811, 78349907, 1253672531,
  3562161, 3562162, 74865331, 4957539, 0, 74889811, 4700755, 4766291, 0,
  3500721, 3500722, 4680371, 4957779, 74885971, 0, 75212371, 76260947, 1218160211,
  3570353, 3570354, 75922099, 79328851, 4696915, 75150931, 0, 1220179539, 0,
  3574449, 3574450, 74877619, 79332947, 4762451, 76199507, 1219196499, 0, 0,
  0, 0, 4758195, 1269401171, 0, 1218098771, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307923, 0, 0, 0,
  0, 0, 0, 0, 1198177363, 0, 1204528723, 0, 0,
  0, 0, 0, 0, 0, 1202439763
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed14 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444820671, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40872928545,
  0, 0, 0, 0, 0, 0, 0, 0, 40870573650,
  0, 0, 0, 0, 0, 0, 0, 0, 40870499955,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910405925,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908243255,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988374821, 0, 2556899621,
  0, 0, 0, 0, 0, 0, 0, 0, 2554532438,
  0, 0, 0, 0, 0, 0, 0, 0, 2556764471
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 3630497, 0, 2451361, 2451617, 39225761,
  0, 0, 0, 0, 3630498, 0, 4745122, 3631266, 58100130,
  0, 0, 0, 0, 4744611, 0, 3831378, 3835474, 61441618,
  0, 0, 0, 0, 4871795, 0, 4879954, 4884050, 78218834,
  3630497, 3630498, 4744611, 4871795, 0, 3631698, 75922002, 58100306, 4758098,
  0, 0, 0, 0, 3631698, 0, 3647058, 4761170, 76129874,
  2451361, 4745122, 3831378, 4879954, 75922002, 3647058, 0, 76183122, 1218082386,
  2451617, 3631266, 3835474, 4884050, 58100306, 4761170, 76183122, 0, 0,
  39225761, 58100130, 61441618, 78218834, 4758098, 76129874, 1218082386, 0, 0,
  0, 0, 0, 0, 58088353, 2452385, 39222177, 39226273, 0,
  0, 0, 0, 0, 58088354, 3632034, 75922338, 58100642, 0,
  0, 0, 0, 0, 75914147, 3847762, 61568594, 61572690, 0,
  0, 0, 0, 0, 78337651, 4896338, 78345810, 78349906, 1253672530,
  58088113, 58088114, 75913907, 79320691, 0, 58112594, 3652178, 4766290, 0,
  2452145, 3631794, 3909202, 4957778, 58108754, 0, 58435154, 76260946, 1218160210,
  39221937, 75922098, 62551634, 79328850, 3648338, 58373714, 0, 1220179538, 0,
  39226033, 58100402, 62555730, 79332946, 4762450, 76199506, 1219196498, 0, 0,
  0, 0, 0, 1269401170, 0, 1218098770, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 929872466, 0, 0, 0,
  0, 0, 0, 0, 929741906, 0, 936093266, 0, 0,
  0, 0, 0, 0, 0, 934004306
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed15 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444821055, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963745,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963730,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910397765,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908366135,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1931561061, 0, 2556899653,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467190,
  0, 0, 0, 0, 0, 0, 0, 0, 2556772663
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 3630497, 0, 4548513, 4548769, 72780193,
  0, 0, 0, 0, 3630498, 0, 4548514, 4548770, 72780194,
  0, 0, 0, 0, 4744611, 0, 4548515, 4548771, 72780195,
  0, 0, 0, 0, 4871795, 0, 0, 4884083, 78218867,
  3630497, 3630498, 4744611, 4871795, 0, 4564595, 75913843, 76174963, 1218074227,
  0, 0, 0, 0, 4564595, 0, 4549235, 4761203, 76129907,
  4548513, 4548514, 4548515, 0, 75913843, 4549235, 0, 72780403, 4758131,
  4548769, 4548770, 4548771, 4884083, 76174963, 4761203, 72780403, 0, 0,
  72780193, 72780194, 72780195, 78218867, 1218074227, 76129907, 4758131, 0, 0,
  0, 0, 0, 0, 58088353, 4549537, 72776609, 72780705, 0,
  0, 0, 0, 0, 58088354, 4549538, 72776610, 72780706, 0,
  0, 0, 0, 0, 75914147, 4549539, 72776611, 72780707, 4758435,
  0, 0, 0, 0, 78337651, 4896371, 0, 78349939, 1253672563,
  58088113, 58088114, 75913907, 79320691, 0, 73053811, 4565875, 1220171379, 0,
  4549297, 4549298, 4549299, 4957811, 73115251, 0, 72788851, 76260979, 1218160243,
  72776369, 72776370, 72776371, 0, 4569715, 72792691, 0, 4766323, 0,
  72780465, 72780466, 72780467, 79332979, 1219188339, 76199539, 4762483, 0, 0,
  0, 0, 4758195, 1269401203, 0, 1218098803, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1168885363, 0, 0, 0,
  0, 0, 0, 0, 1170974323, 0, 1164622963, 0, 0,
  0, 0, 0, 0, 0, 1164753523
]⟩
  edges := 16
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed16 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34453340479, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052705,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052690,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988370741, 0, 2556903733,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467158,
  0, 0, 0, 0, 0, 0, 0, 0, 2556768583
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 56002977,
  0, 0, 0, 0, 4679074, 0, 3499938, 3500194, 56002978,
  0, 0, 0, 0, 4679075, 0, 4745123, 4679843, 74877347,
  0, 0, 0, 0, 4871811, 0, 4879955, 4884051, 78218835,
  4679073, 4679074, 4679075, 4871811, 0, 4680275, 75922003, 74877523, 4758099,
  0, 0, 0, 0, 4680275, 0, 4695635, 4761171, 76129875,
  3499937, 3499938, 4745123, 4879955, 75922003, 4695635, 0, 76183123, 1218082387,
  3500193, 3500194, 4679843, 4884051, 74877523, 4761171, 76183123, 0, 0,
  56002977, 56002978, 74877347, 78218835, 4758099, 76129875, 1218082387, 0, 0,
  0, 0, 0, 0, 74865569, 3500961, 55999393, 56003489, 0,
  0, 0, 0, 0, 74865570, 3500962, 55999394, 56003490, 0,
  0, 0, 0, 0, 74865571, 4680611, 75922339, 74877859, 4758435,
  0, 0, 0, 0, 78337667, 4896339, 78345811, 78349907, 1253672531,
  74865329, 74865330, 74865331, 79320707, 0, 74889811, 4700755, 4766291, 0,
  3500721, 3500722, 4680371, 4957779, 74885971, 0, 75212371, 76260947, 1218160211,
  55999153, 55999154, 75922099, 79328851, 4696915, 75150931, 0, 1220179539, 0,
  56003249, 56003250, 74877619, 79332947, 4762451, 76199507, 1219196499, 0, 0,
  0, 0, 4758195, 1269401171, 0, 1218098771, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307923, 0, 0, 0,
  0, 0, 0, 0, 1198177363, 0, 1204528723, 0, 0,
  0, 0, 0, 0, 0, 1202439763
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed17 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34430275711, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632370,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632355,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908173895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1948477461, 0, 2556641813,
  0, 0, 0, 0, 0, 0, 0, 0, 2551391350,
  0, 0, 0, 0, 0, 0, 0, 0, 2556633415
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 0, 4679841, 3574177,
  0, 0, 0, 0, 2774657, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 3823233, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 4871809, 0, 4879953, 4884049, 78218833,
  4679073, 2774657, 3823233, 4871809, 0, 4680273, 3570257, 3574353, 57186897,
  0, 0, 0, 0, 4680273, 0, 4695633, 4680321, 3582337,
  0, 2782801, 3831377, 4879953, 3570257, 4695633, 0, 75138641, 1202292305,
  4679841, 2786897, 3835473, 4884049, 3574353, 4680321, 75138641, 0, 0,
  3574177, 44664401, 61441617, 78218833, 57186897, 3582337, 1202292305, 0, 0,
  0, 0, 0, 0, 3562401, 4680609, 3570593, 3574689, 57187233,
  0, 0, 0, 0, 44783233, 2799185, 44791377, 44795473, 0,
  0, 0, 0, 0, 61560449, 3847761, 61568593, 61572689, 0,
  0, 0, 0, 0, 78337665, 4896337, 78345809, 78349905, 1253672529,
  3562161, 45766273, 62543489, 79320705, 0, 3586641, 4700753, 57195089, 0,
  4680369, 2860625, 3909201, 4957777, 3582801, 0, 75212369, 3582849, 57325953,
  3570353, 45774417, 62551633, 79328849, 4696913, 75150929, 0, 1202423377, 0,
  3574449, 45778513, 62555729, 79332945, 57191249, 3586689, 1203406417, 0, 0,
  57186993, 0, 0, 1269401169, 0, 57387393, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 57457233, 0, 0, 0,
  0, 0, 0, 0, 57326673, 0, 1204528721, 0, 0,
  0, 0, 0, 0, 0, 1202439761
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed18 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34430273663, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632370,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632355,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908173895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1949460501, 0, 2556903957,
  0, 0, 0, 0, 0, 0, 0, 0, 2551391350,
  0, 0, 0, 0, 0, 0, 0, 0, 2556571975
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 0, 4679841, 2525601,
  0, 0, 0, 0, 2774657, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 3823233, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 4871809, 0, 4879953, 4884049, 78218833,
  4679073, 2774657, 3823233, 4871809, 0, 4680273, 2521681, 2525777, 40409681,
  0, 0, 0, 0, 4680273, 0, 4695633, 4680321, 2533761,
  0, 2782801, 3831377, 4879953, 2521681, 4695633, 0, 75138641, 1202292305,
  4679841, 2786897, 3835473, 4884049, 2525777, 4680321, 75138641, 0, 0,
  2525601, 44664401, 61441617, 78218833, 40409681, 2533761, 1202292305, 0, 0,
  0, 0, 0, 0, 2513825, 4680609, 2522017, 2526113, 40410017,
  0, 0, 0, 0, 44783233, 2799185, 44791377, 44795473, 0,
  0, 0, 0, 0, 61560449, 3847761, 61568593, 61572689, 0,
  0, 0, 0, 0, 78337665, 4896337, 78345809, 78349905, 1253672529,
  2513585, 45766273, 62543489, 79320705, 0, 2538065, 4700753, 40417873, 0,
  4680369, 2860625, 3909201, 4957777, 2534225, 0, 75212369, 2534273, 40548737,
  2521777, 45774417, 62551633, 79328849, 4696913, 75150929, 0, 1202423377, 0,
  2525873, 45778513, 62555729, 79332945, 40414033, 2538113, 1203406417, 0, 0,
  40409777, 0, 0, 1269401169, 0, 40610177, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40680017, 0, 0, 0,
  0, 0, 0, 0, 40549457, 0, 1204528721, 0, 0,
  0, 0, 0, 0, 0, 1202439761
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed19 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34430271615, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632370,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632355,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908173895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1949440101, 0, 2556903957,
  0, 0, 0, 0, 0, 0, 0, 0, 2551391350,
  0, 0, 0, 0, 0, 0, 0, 0, 2556760647
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 0, 4679841, 74877345,
  0, 0, 0, 0, 2774657, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 3823233, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 4871809, 0, 4879953, 4884049, 78218833,
  4679073, 2774657, 3823233, 4871809, 0, 4680273, 75126401, 74877521, 1198037585,
  0, 0, 0, 0, 4680273, 0, 4695633, 4680321, 74885505,
  0, 2782801, 3831377, 4879953, 75126401, 4695633, 0, 75138641, 1202292305,
  4679841, 2786897, 3835473, 4884049, 74877521, 4680321, 75138641, 0, 0,
  74877345, 44664401, 61441617, 78218833, 1198037585, 74885505, 1202292305, 0, 0,
  0, 0, 0, 0, 74865569, 4680609, 0, 74877857, 1198037921,
  0, 0, 0, 0, 44783233, 2799185, 44791377, 44795473, 0,
  0, 0, 0, 0, 61560449, 3847761, 61568593, 61572689, 0,
  0, 0, 0, 0, 78337665, 4896337, 78345809, 78349905, 1253672529,
  74865329, 45766273, 62543489, 79320705, 0, 74889809, 4700753, 1198045777, 0,
  4680369, 2860625, 3909201, 4957777, 74885969, 0, 75212369, 74886017, 1198176641,
  0, 45774417, 62551633, 79328849, 4696913, 75150929, 0, 1202423377, 0,
  74877617, 45778513, 62555729, 79332945, 1198041937, 74889857, 1203406417, 0, 0,
  1198037681, 0, 0, 1269401169, 0, 1198238081, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307921, 0, 0, 0,
  0, 0, 0, 0, 1198177361, 0, 1204528721, 0, 0,
  0, 0, 0, 0, 0, 1202439761
]⟩
  edges := 16
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed20 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34432368767, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40839181905,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40840422675,
  0, 0, 0, 0, 0, 0, 0, 0, 40838977140,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908173895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988248341, 0, 2556903957,
  0, 0, 0, 0, 0, 0, 0, 0, 2552508758,
  0, 0, 0, 0, 0, 0, 0, 0, 2556760647
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2647969, 4679841, 74877345,
  0, 0, 0, 0, 4679074, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 3823234, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 4871810, 0, 4879953, 4884049, 78218833,
  4679073, 4679074, 3823234, 4871810, 0, 4680273, 42367569, 74877521, 2660945,
  0, 0, 0, 0, 4680273, 0, 4695633, 2664017, 42575441,
  2647969, 2782801, 3831377, 4879953, 42367569, 4695633, 0, 42628689, 681211473,
  4679841, 2786897, 3835473, 4884049, 74877521, 2664017, 42628689, 0, 0,
  74877345, 44664401, 61441617, 78218833, 2660945, 42575441, 681211473, 0, 0,
  0, 0, 0, 0, 74865569, 4680609, 42367905, 74877857, 0,
  0, 0, 0, 0, 74865570, 2799185, 44791377, 44795473, 716801617,
  0, 0, 0, 0, 61560450, 3847761, 61568593, 61572689, 0,
  0, 0, 0, 0, 78337666, 4896337, 78345809, 78349905, 0,
  74865329, 74865330, 62543490, 79320706, 0, 74889809, 4700753, 2669137, 0,
  4680369, 2860625, 3909201, 4957777, 74885969, 0, 75212369, 42706513, 681289297,
  42367665, 45774417, 62551633, 79328849, 4696913, 75150929, 0, 683308625, 0,
  74877617, 45778513, 62555729, 79332945, 2665297, 42645073, 682325585, 0, 0,
  0, 732530257, 0, 0, 0, 681227857, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307921, 0, 0, 0,
  0, 0, 0, 0, 1198177361, 0, 1204528721, 0, 0,
  0, 0, 0, 0, 0, 1202439761
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed21 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34432377023, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409555,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467365,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908239175,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1949378661, 0, 2556703013,
  0, 0, 0, 0, 0, 0, 0, 0, 2552435830,
  0, 0, 0, 0, 0, 0, 0, 0, 2556764487
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2451361, 2451617, 4622753,
  0, 0, 0, 0, 4679074, 0, 0, 4679842, 4622754,
  0, 0, 0, 0, 3823234, 0, 3831378, 3835474, 61441618,
  0, 0, 0, 0, 4871810, 0, 4879954, 4884050, 78218834,
  4679073, 4679074, 3823234, 4871810, 0, 4680274, 4618834, 4622930, 73964114,
  0, 0, 0, 0, 4680274, 0, 4695634, 4680322, 4630914,
  2451361, 0, 3831378, 4879954, 4618834, 4695634, 0, 75138642, 1202292306,
  2451617, 4679842, 3835474, 4884050, 4622930, 4680322, 75138642, 0, 0,
  4622753, 4622754, 61441618, 78218834, 73964114, 4630914, 1202292306, 0, 0,
  0, 0, 0, 0, 4610977, 2452385, 4619169, 4623265, 0,
  0, 0, 0, 0, 4610978, 4680610, 4619170, 4623266, 73964450,
  0, 0, 0, 0, 61560450, 3847762, 61568594, 61572690, 0,
  0, 0, 0, 0, 78337666, 4896338, 78345810, 78349906, 1253672530,
  4610737, 4610738, 62543490, 79320706, 0, 4635218, 4700754, 73972306, 0,
  2452145, 4680370, 3909202, 4957778, 4631378, 0, 75212370, 4631426, 74103170,
  4618929, 4618930, 62551634, 79328850, 4696914, 75150930, 0, 1202423378, 0,
  4623025, 4623026, 62555730, 79332946, 73968466, 4635266, 1203406418, 0, 0,
  0, 73964210, 0, 1269401170, 0, 74164610, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74234450, 0, 0, 0,
  0, 0, 0, 0, 74103890, 0, 1204528722, 0, 0,
  0, 0, 0, 0, 0, 1202439762
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed22 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34436563071, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40854910545,
  0, 0, 0, 0, 0, 0, 0, 0, 40857199890,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40854705780,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908173895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988313621, 0, 2556903957,
  0, 0, 0, 0, 0, 0, 0, 0, 2553553238,
  0, 0, 0, 0, 0, 0, 0, 0, 2556760647
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3696545, 4679841, 74877345,
  0, 0, 0, 0, 4679074, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 4679075, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 4871811, 0, 4879953, 4884049, 78218833,
  4679073, 4679074, 4679075, 4871811, 0, 4680273, 59144785, 74877521, 3709521,
  0, 0, 0, 0, 4680273, 0, 4695633, 3712593, 59352657,
  3696545, 2782801, 3831377, 4879953, 59144785, 4695633, 0, 59405905, 949646929,
  4679841, 2786897, 3835473, 4884049, 74877521, 3712593, 59405905, 0, 0,
  74877345, 44664401, 61441617, 78218833, 3709521, 59352657, 949646929, 0, 0,
  0, 0, 0, 0, 74865569, 4680609, 59145121, 74877857, 0,
  0, 0, 0, 0, 74865570, 2799185, 44791377, 44795473, 0,
  0, 0, 0, 0, 74865571, 3847761, 61568593, 61572689, 985237073,
  0, 0, 0, 0, 78337667, 4896337, 78345809, 78349905, 0,
  74865329, 74865330, 74865331, 79320707, 0, 74889809, 4700753, 3717713, 0,
  4680369, 2860625, 3909201, 4957777, 74885969, 0, 75212369, 59483729, 949724753,
  59144881, 45774417, 62551633, 79328849, 4696913, 75150929, 0, 951744081, 0,
  74877617, 45778513, 62555729, 79332945, 3713873, 59422289, 950761041, 0, 0,
  0, 0, 1000965713, 0, 0, 949663313, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1198307921, 0, 0, 0,
  0, 0, 0, 0, 1198177361, 0, 1204528721, 0, 0,
  0, 0, 0, 0, 0, 1202439761
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed23 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34436565311, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40858186785,
  0, 0, 0, 0, 0, 0, 0, 0, 40858186770,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910463285,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908300615,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1947363381, 0, 2556576053,
  0, 0, 0, 0, 0, 0, 0, 0, 2553418870,
  0, 0, 0, 0, 0, 0, 0, 0, 2556571975
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 3499937, 3500193, 2525601,
  0, 0, 0, 0, 4679074, 0, 3499938, 3500194, 56002978,
  0, 0, 0, 0, 4679075, 0, 0, 4679843, 3840098,
  0, 0, 0, 0, 4871811, 0, 4879955, 4884051, 4888674,
  4679073, 4679074, 4679075, 4871811, 0, 4680275, 4695394, 3712354, 59352418,
  0, 0, 0, 0, 4680275, 0, 4695635, 4680323, 3709538,
  3499937, 3499938, 0, 4879955, 4695394, 4695635, 0, 3712866, 59352930,
  3500193, 3500194, 4679843, 4884051, 3712354, 4680323, 3712866, 0, 0,
  2525601, 56002978, 3840098, 4888674, 59352418, 3709538, 59352930, 0, 0,
  0, 0, 0, 0, 2513825, 3500961, 2522017, 2526113, 0,
  0, 0, 0, 0, 74865570, 3500962, 55999394, 56003490, 0,
  0, 0, 0, 0, 3847522, 4680611, 3848034, 3848290, 61577314,
  0, 0, 0, 0, 4896098, 4896339, 4896610, 4896866, 78354530,
  2513585, 74865330, 3908962, 4957538, 0, 3517282, 75212130, 59483490, 0,
  3500721, 3500722, 4680371, 4957779, 3521122, 0, 4700770, 3717730, 59357794,
  2521777, 55999154, 3909474, 4958050, 75150690, 4696930, 0, 59484002, 0,
  2525873, 56003250, 3909730, 4958306, 59422050, 3713890, 59422562, 0, 0,
  0, 0, 62560354, 79337570, 0, 59353954, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 56278114, 0, 0, 0,
  0, 0, 0, 0, 56408674, 0, 75283042, 0, 0,
  0, 0, 0, 0, 0, 75152482
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed24 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444955775, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052210,
  0, 0, 0, 0, 0, 0, 0, 0, 40877052195,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908173895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988375061, 0, 2556641813,
  0, 0, 0, 0, 0, 0, 0, 0, 2554536278,
  0, 0, 0, 0, 0, 0, 0, 0, 2556633415
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 4745121, 4679841, 3574177,
  0, 0, 0, 0, 4679074, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 4679075, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 0, 0, 4879953, 4884049, 78218833,
  4679073, 4679074, 4679075, 0, 0, 4680273, 3570257, 3574353, 4758097,
  0, 0, 0, 0, 4680273, 0, 4695633, 4761169, 76129873,
  4745121, 2782801, 3831377, 4879953, 3570257, 4695633, 0, 76183121, 1218082385,
  4679841, 2786897, 3835473, 4884049, 3574353, 4761169, 76183121, 0, 0,
  3574177, 44664401, 61441617, 78218833, 4758097, 76129873, 1218082385, 0, 0,
  0, 0, 0, 0, 3562401, 4680609, 3570593, 3574689, 4758433,
  0, 0, 0, 0, 3562402, 2799185, 44791377, 44795473, 0,
  0, 0, 0, 0, 74865571, 3847761, 61568593, 61572689, 0,
  0, 0, 0, 0, 4896099, 4896337, 78345809, 78349905, 1253672529,
  3562161, 3562162, 74865331, 4957539, 0, 3586641, 4700753, 4766289, 0,
  4680369, 2860625, 3909201, 4957777, 3582801, 0, 75212369, 76260945, 1218160209,
  3570353, 45774417, 62551633, 79328849, 4696913, 75150929, 0, 1220179537, 0,
  3574449, 45778513, 62555729, 79332945, 4762449, 76199505, 1219196497, 0, 0,
  4758193, 0, 0, 1269401169, 0, 1218098769, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 57457233, 0, 0, 0,
  0, 0, 0, 0, 57326673, 0, 1204528721, 0, 0,
  0, 0, 0, 0, 0, 1202439761
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed25 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444820799, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40871475045,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40871474535,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988370741, 0, 2554410853,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467158,
  0, 0, 0, 0, 0, 0, 0, 0, 2554410343
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 3630497, 0, 3499937, 3500193, 56002977,
  0, 0, 0, 0, 3630498, 0, 3499938, 3500194, 56002978,
  0, 0, 0, 0, 4744611, 0, 4745123, 0, 0,
  0, 0, 0, 0, 4871795, 0, 4879955, 4884051, 78218835,
  3630497, 3630498, 4744611, 4871795, 0, 4745811, 75922003, 76174963, 4758099,
  0, 0, 0, 0, 4745811, 0, 4745843, 4761171, 76129875,
  3499937, 3499938, 4745123, 4879955, 75922003, 4745843, 0, 76183123, 1218082387,
  3500193, 3500194, 0, 4884051, 76174963, 4761171, 76183123, 0, 0,
  56002977, 56002978, 0, 78218835, 4758099, 76129875, 1218082387, 0, 0,
  0, 0, 0, 0, 58088353, 3500961, 55999393, 56003489, 4758433,
  0, 0, 0, 0, 58088354, 3500962, 55999394, 56003490, 4758434,
  0, 0, 0, 0, 75914147, 4746147, 75922339, 0, 4758435,
  0, 0, 0, 0, 78337651, 4896339, 78345811, 78349907, 1253672531,
  58088113, 58088114, 75913907, 79320691, 0, 75938387, 1214757459, 4766291, 0,
  3500721, 3500722, 4745907, 4957779, 75934547, 0, 75934579, 76260947, 1218160211,
  55999153, 55999154, 75922099, 79328851, 1214753619, 75938419, 0, 1220179539, 0,
  56003249, 56003250, 0, 79332947, 4762451, 76199507, 1219196499, 0, 0,
  4758193, 4758194, 4758195, 1269401171, 0, 1218098771, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215085139, 0, 0, 0,
  0, 0, 0, 0, 1214954579, 0, 1214954611, 0, 0,
  0, 0, 0, 0, 0, 1215085171
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed26 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444820607, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40871622225,
  0, 0, 0, 0, 0, 0, 0, 0, 40872928530,
  0, 0, 0, 0, 0, 0, 0, 0, 40871482995,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910406165,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908177975,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1988375061, 0, 2556899861,
  0, 0, 0, 0, 0, 0, 0, 0, 2554536278,
  0, 0, 0, 0, 0, 0, 0, 0, 2556760631
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 3630497, 0, 4745121, 3631265, 58100129,
  0, 0, 0, 0, 3630498, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 4744611, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 4871795, 0, 4879953, 4884049, 78218833,
  3630497, 3630498, 4744611, 4871795, 0, 3631697, 75922001, 58100305, 4758097,
  0, 0, 0, 0, 3631697, 0, 3647057, 4761169, 76129873,
  4745121, 2782801, 3831377, 4879953, 75922001, 3647057, 0, 76183121, 1218082385,
  3631265, 2786897, 3835473, 4884049, 58100305, 4761169, 76183121, 0, 0,
  58100129, 44664401, 61441617, 78218833, 4758097, 76129873, 1218082385, 0, 0,
  0, 0, 0, 0, 58088353, 3632033, 75922337, 58100641, 0,
  0, 0, 0, 0, 58088354, 2799185, 44791377, 44795473, 0,
  0, 0, 0, 0, 75914147, 3847761, 61568593, 61572689, 0,
  0, 0, 0, 0, 78337651, 4896337, 78345809, 78349905, 1253672529,
  58088113, 58088114, 75913907, 79320691, 0, 58112593, 3652177, 4766289, 0,
  3631793, 2860625, 3909201, 4957777, 58108753, 0, 58435153, 76260945, 1218160209,
  75922097, 45774417, 62551633, 79328849, 3648337, 58373713, 0, 1220179537, 0,
  58100401, 45778513, 62555729, 79332945, 4762449, 76199505, 1219196497, 0, 0,
  0, 0, 0, 1269401169, 0, 1218098769, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 929872465, 0, 0, 0,
  0, 0, 0, 0, 929741905, 0, 936093265, 0, 0,
  0, 0, 0, 0, 0, 934004305
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed27 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444823103, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963745,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963730,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910397765,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908366135,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1930586181, 0, 2556571973,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467190,
  0, 0, 0, 0, 0, 0, 0, 0, 2556576055
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 3630497, 0, 4548513, 4548769, 2525601,
  0, 0, 0, 0, 3630498, 0, 4548514, 4548770, 72780194,
  0, 0, 0, 0, 4744611, 0, 4548515, 4548771, 3840098,
  0, 0, 0, 0, 4871795, 0, 0, 4884083, 4888674,
  3630497, 3630498, 4744611, 4871795, 0, 4564595, 3646818, 4760930, 76129634,
  0, 0, 0, 0, 4564595, 0, 4549235, 4761203, 4758114,
  4548513, 4548514, 4548515, 0, 3646818, 4549235, 0, 4761442, 76130146,
  4548769, 4548770, 4548771, 4884083, 4760930, 4761203, 4761442, 0, 0,
  2525601, 72780194, 3840098, 4888674, 76129634, 4758114, 76130146, 0, 0,
  0, 0, 0, 0, 2513825, 4549537, 2522017, 2526113, 0,
  0, 0, 0, 0, 58088354, 4549538, 72776610, 72780706, 0,
  0, 0, 0, 0, 3847522, 4549539, 3848034, 3848290, 61577314,
  0, 0, 0, 0, 4896098, 4896371, 4896610, 4896866, 78354530,
  2513585, 58088114, 3908962, 4957538, 0, 4565858, 58434914, 76260706, 0,
  4549297, 4549298, 4549299, 4957811, 4569698, 0, 3652194, 4766306, 76135010,
  2521777, 72776370, 3909474, 4958050, 58373474, 3648354, 0, 76261218, 0,
  2525873, 72780466, 3909730, 4958306, 76199266, 4762466, 76199778, 0, 0,
  0, 0, 62560354, 79337570, 0, 76131170, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 73055330, 0, 0, 0,
  0, 0, 0, 0, 73185890, 0, 58505826, 0, 0,
  0, 0, 0, 0, 0, 58375266
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed28 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34430279807, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632370,
  0, 0, 0, 0, 0, 0, 0, 0, 40824632355,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467605,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908173895,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1949440101, 0, 2556703253,
  0, 0, 0, 0, 0, 0, 0, 0, 2551391350,
  0, 0, 0, 0, 0, 0, 0, 0, 2556760647
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 0, 4679841, 4622753,
  0, 0, 0, 0, 2774657, 0, 2782801, 2786897, 44664401,
  0, 0, 0, 0, 3823233, 0, 3831377, 3835473, 61441617,
  0, 0, 0, 0, 4871809, 0, 4879953, 4884049, 78218833,
  4679073, 2774657, 3823233, 4871809, 0, 4680273, 4618833, 4622929, 73964113,
  0, 0, 0, 0, 4680273, 0, 4695633, 4680321, 4630913,
  0, 2782801, 3831377, 4879953, 4618833, 4695633, 0, 75138641, 1202292305,
  4679841, 2786897, 3835473, 4884049, 4622929, 4680321, 75138641, 0, 0,
  4622753, 44664401, 61441617, 78218833, 73964113, 4630913, 1202292305, 0, 0,
  0, 0, 0, 0, 4610977, 4680609, 4619169, 4623265, 73964449,
  0, 0, 0, 0, 44783233, 2799185, 44791377, 44795473, 0,
  0, 0, 0, 0, 61560449, 3847761, 61568593, 61572689, 0,
  0, 0, 0, 0, 78337665, 4896337, 78345809, 78349905, 1253672529,
  4610737, 45766273, 62543489, 79320705, 0, 4635217, 4700753, 73972305, 0,
  4680369, 2860625, 3909201, 4957777, 4631377, 0, 75212369, 4631425, 74103169,
  4618929, 45774417, 62551633, 79328849, 4696913, 75150929, 0, 1202423377, 0,
  4623025, 45778513, 62555729, 79332945, 73968465, 4635265, 1203406417, 0, 0,
  73964209, 0, 0, 1269401169, 0, 74164609, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74234449, 0, 0, 0,
  0, 0, 0, 0, 74103889, 0, 1204528721, 0, 0,
  0, 0, 0, 0, 0, 1202439761
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed29 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34432369855, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409585,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40841409555,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910467365,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908239175,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1949394981, 0, 2556903717,
  0, 0, 0, 0, 0, 0, 0, 0, 2552435830,
  0, 0, 0, 0, 0, 0, 0, 0, 2556764487
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 4679073, 0, 2451361, 2451617, 39225761,
  0, 0, 0, 0, 4679074, 0, 0, 4679842, 2791521,
  0, 0, 0, 0, 3823234, 0, 3831378, 3835474, 3840097,
  0, 0, 0, 0, 4871810, 0, 4879954, 4884050, 4888673,
  4679073, 4679074, 3823234, 4871810, 0, 4680274, 4695393, 2663777, 42575201,
  0, 0, 0, 0, 4680274, 0, 4695634, 4680322, 2660961,
  2451361, 0, 3831378, 4879954, 4695393, 4695634, 0, 2664289, 42575713,
  2451617, 4679842, 3835474, 4884050, 2663777, 4680322, 2664289, 0, 0,
  39225761, 2791521, 3840097, 4888673, 42575201, 2660961, 42575713, 0, 0,
  0, 0, 0, 0, 74865569, 2452385, 39222177, 39226273, 0,
  0, 0, 0, 0, 2798945, 4680610, 2799457, 2799713, 44800097,
  0, 0, 0, 0, 3847521, 3847762, 3848033, 3848289, 0,
  0, 0, 0, 0, 4896097, 4896338, 4896609, 4896865, 78354529,
  74865329, 2860385, 3908961, 4957537, 0, 2468705, 75212129, 42706273, 0,
  2452145, 4680370, 3909202, 4957778, 2472545, 0, 4700769, 2669153, 42580577,
  39221937, 2860897, 3909473, 4958049, 75150689, 4696929, 0, 42706785, 0,
  39226033, 2861153, 3909729, 4958305, 42644833, 2665313, 42645345, 0, 0,
  0, 45783137, 0, 79337569, 0, 42576737, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 39500897, 0, 0, 0,
  0, 0, 0, 0, 39631457, 0, 75283041, 0, 0,
  0, 0, 0, 0, 0, 75152481
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed30 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444825151, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963745,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963730,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910397765,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908366135,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1931561061, 0, 2556633413,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467190,
  0, 0, 0, 0, 0, 0, 0, 0, 2556772663
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 3630497, 0, 4548513, 4548769, 3574177,
  0, 0, 0, 0, 3630498, 0, 4548514, 4548770, 3574178,
  0, 0, 0, 0, 4744611, 0, 4548515, 4548771, 72780195,
  0, 0, 0, 0, 4871795, 0, 0, 4884083, 4888675,
  3630497, 3630498, 4744611, 4871795, 0, 4564595, 4564835, 4760931, 76129635,
  0, 0, 0, 0, 4564595, 0, 4549235, 4761203, 4758115,
  4548513, 4548514, 4548515, 0, 4564835, 4549235, 0, 4761443, 76130147,
  4548769, 4548770, 4548771, 4884083, 4760931, 4761203, 4761443, 0, 0,
  3574177, 3574178, 72780195, 4888675, 76129635, 4758115, 76130147, 0, 0,
  0, 0, 0, 0, 3562401, 4549537, 3570593, 3574689, 0,
  0, 0, 0, 0, 3562402, 4549538, 3570594, 3574690, 0,
  0, 0, 0, 0, 75914147, 4549539, 72776611, 72780707, 4758435,
  0, 0, 0, 0, 4896099, 4896371, 4896611, 4896867, 78354531,
  3562161, 3562162, 75913907, 4957539, 0, 4565859, 73054051, 76260707, 0,
  4549297, 4549298, 4549299, 4957811, 4569699, 0, 72788851, 4766307, 76135011,
  3570353, 3570354, 72776371, 4958051, 73115491, 72792691, 0, 76261219, 0,
  3574449, 3574450, 72780467, 4958307, 76199267, 4762467, 76199779, 0, 0,
  0, 0, 4758195, 79337571, 0, 76131171, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 73055331, 0, 0, 0,
  0, 0, 0, 0, 73185891, 0, 1164622963, 0, 0,
  0, 0, 0, 0, 0, 1164753523
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def seed31 : CliqueBoxSeed 9 4 3 8 (by decide) where
  report := ⟨34444822079, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963745,
  0, 0, 0, 0, 0, 0, 0, 0, 40874963730,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40910397765,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 40908366135,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 1931569221, 0, 2556899653,
  0, 0, 0, 0, 0, 0, 0, 0, 2554467190,
  0, 0, 0, 0, 0, 0, 0, 0, 2556772663
]⟩, 3, [4, 5, 6, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 3630497, 0, 4548513, 4548769, 72780193,
  0, 0, 0, 0, 3630498, 0, 4548514, 4548770, 2791521,
  0, 0, 0, 0, 4744611, 0, 4548515, 4548771, 3840097,
  0, 0, 0, 0, 4871795, 0, 0, 4884083, 4888673,
  3630497, 3630498, 4744611, 4871795, 0, 4564595, 3646817, 4760929, 76129633,
  0, 0, 0, 0, 4564595, 0, 4549235, 4761203, 4758113,
  4548513, 4548514, 4548515, 0, 3646817, 4549235, 0, 4761441, 76130145,
  4548769, 4548770, 4548771, 4884083, 4760929, 4761203, 4761441, 0, 0,
  72780193, 2791521, 3840097, 4888673, 76129633, 4758113, 76130145, 0, 0,
  0, 0, 0, 0, 58088353, 4549537, 72776609, 72780705, 0,
  0, 0, 0, 0, 2798945, 4549538, 2799457, 2799713, 0,
  0, 0, 0, 0, 3847521, 4549539, 3848033, 3848289, 61577313,
  0, 0, 0, 0, 4896097, 4896371, 4896609, 4896865, 78354529,
  58088113, 2860385, 3908961, 4957537, 0, 4565857, 58434913, 76260705, 0,
  4549297, 4549298, 4549299, 4957811, 4569697, 0, 3652193, 4766305, 76135009,
  72776369, 2860897, 3909473, 4958049, 58373473, 3648353, 0, 76261217, 0,
  72780465, 2861153, 3909729, 4958305, 76199265, 4762465, 76199777, 0, 0,
  0, 0, 62560353, 79337569, 0, 76131169, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 73055329, 0, 0, 0,
  0, 0, 0, 0, 73185889, 0, 58505825, 0, 0,
  0, 0, 0, 0, 0, 58375265
]⟩
  edges := 28
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch0 : Array (CliqueBoxSeed 9 4 3 8 (by decide)) :=
  #[seed0, seed1, seed2, seed3, seed4, seed5, seed6, seed7, seed8, seed9, seed10, seed11, seed12, seed13, seed14, seed15, seed16, seed17, seed18, seed19, seed20, seed21, seed22, seed23, seed24, seed25, seed26, seed27, seed28, seed29, seed30, seed31]

end RamseyC11.CliqueProfiles.Ear4Length4
end

section
namespace RamseyC11.CliqueProfiles.Ear4Length4

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def plan : CliqueBoxPlan 4 5 3 8 where
  first := 0
  last := 2
  spine := 3
  seeds := batch0
  ears := #[
  75073107, 74877267, 4818515, 4679827, 3500178, 3500177, 4687443, 4679763, 4748883,
  74803347, 4745043, 4675203, 4548755, 75073106, 74877266, 4818514, 3769938, 2451601,
  4687442, 4679762, 4748882, 4745042, 4757074, 75073105, 74877265, 4818513, 3769937,
  2721361, 4687441, 4679761, 4757073, 4748881, 4745041, 4622675, 4757075, 4622674,
  76117586, 4675201, 4622673, 76117585, 3574098, 4679826, 74803346, 4548754, 3574097,
  4675202, 2647889, 4692066, 3512418, 3504226, 4675682, 2525521, 4679825, 74803345,
  4548753, 3696465, 4692065, 3512417, 3504225, 4675681, 2463841, 2455649, 4679041,
  3696466, 72780147, 4548979, 72975987, 4818547, 4548723, 4556403, 76109427, 4740723,
  77096307, 4744563, 58295890, 58100050, 3631250, 3638866, 3631186, 58026130, 3626626,
  3626625, 58295889, 58100049, 3638865, 3631185, 4622707, 4757107, 73962867, 4621683,
  4692067, 4560995, 4552803, 4675683, 3630465, 3643490, 4560994, 4552802, 3627106,
  3631490, 3631249, 58026129, 2651729, 3643489, 4560993, 4552801, 3627105, 3630466,
  3700306, 2451329, 3700305, 72780146, 4548978, 72975986, 4818546, 3769970, 4548722,
  4556402, 4757106, 76109426, 4740722, 77096306, 60319090, 4744562, 56002930, 3500402,
  56198770, 3500146, 3507826, 2578049, 41518673, 41322833, 2582673, 2590289, 2582609,
  2582913, 41248913, 4622706, 73962866, 4621682, 2581889, 3574130, 57185650, 3573106,
  2594913, 2578529, 3692146, 3695986, 3499905
]
  accepted := fun x => checkedCentralProfiles (m:=9) x 5 7 8
  exactCore := false

end RamseyC11.CliqueProfiles.Ear4Length4
end

section
namespace RamseyC11.CliqueProfiles.Ear4Length4

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def partition0 : Array Nat := #[
  46
]

theorem checked0 : cliqueCoverage plan 34427912255 68718985215 partition0=true := by decide +kernel

theorem covered0 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34427912255 x) (xHi : packedSubset x 68718985215)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked0 h (by decide) F loX xHi correct sorted present noClique absent

private def partition1 : Array Nat := #[
  2298776926327115438700672627719369871401894444459163660, 3258119755143379146042564714065342406156865447785070617, 2681906657617399236740453411676390407696944342592651311, 2394559382705118862617960069060413524357582784825262109,
  103349243559926691327112943487844957495310910608987914267, 2873471523295454258919102219035568846984059968926322704, 103540799656439173763534710303658391679496866904066228255, 2202994493499058649556411448047706627297007707784283188,
  102677269929349744628680711925621782416248874265214517272, 2586122786814991620250937809272988293368522821602312226, 103445023069706874026912634341637702694102045333114388508, 2777689090467397448600330485047472876690789634448950327,
  102870331395786060522407973068961300860433959263026479134, 862094509490542152894208059228702881717574190392149052, 3065036388951567198997104221221531205008820384990298131, 104307050350209909142128063089380538621826271575242047521,
  104115503089765231133263099665432714522730338519961764930, 2298776926327115459869990809601270305477827035185546304, 3258138754664664447780501361968167717836120974908129305, 392420638921567994905579433460049288687101182782660739119,
  2969253956123510728960699328943736182678527875073904640, 103061915261253721330060752494251984541454933729241792544, 392606249605847568215737455432697432128543001733190779969, 2017386799460536448109348620605444200498577867339072582,
  3256601254607680139069913847322005165407088920619319318, 104498632753863364884166590565609910916494042040039702575, 2107212060648698350751047560362281136532343835465417797, 4501755343085153252875078930734369561187379653606113303,
  2396133420436842956885543085977608509924273381057889351, 105169109783659766655383971455463648972103352669840343067, 2394559359155171908742593468795795618790418006524625995, 4501755366768549757965681649385973175837575869863034907,
  392324846325420627166410814152848728093341436059733984327, 2394559359155171908742270450635061336859593017670369359, 4501755366255632618399477317130651655566663555225485339, 2777689090467397454078287257788604773824707105010025520,
  393374026130364697678216187742519799305959547977194209310, 2969253956123510728960699328943736182678527875341094913, 103061905030452356791456898606288043995068339231228231712, 2298776926327115438700996438116999778515050389304640565,
  3258119755143379146042564714065342406156865447785070617, 2681906657617399236740453411676390573717641143417569327, 103157678694471285093993065663253780763980236192275628061, 2681906657617040233365395048856379839281593789407757368,
  105839540021853814607799216468382913837444385574636879901, 4310155492043657552714560743274311321743141363569656882, 2969253956123510728960699328943736182678527875073900553, 103061915261253728475990457833959717272321689796374233120,
  392606249605847568215737455432697432128543001733190779969, 2017386799460536448109348620605444200498577867340448838, 3256601254607680139069913847322005165407088920619319318, 104498632753863364884166590565635298358705949252708532271,
  2681906657617040233365395048856304631905723762132714565, 106031120963983336016899446353840480556246879944312750109, 2969253956123510728960699330233679715183602183987790911, 104594412263375940002713383289257957036768842769714184224,
  2777689090467397448600330485047472876690789634448884803, 104115533714085174158104248084611316448727670517156216862, 766313538163106930618287824485043630632085905254646848, 2873471523295454258919102219035568846984042458076741677,
  105169109783971974685147644942606034189156326085243174943, 3160818821779623669033509034272372639197543106204468299, 393182496341305404073859626878731057745777086549276688418, 2969253956123510728960699328943736182678527875341094913,
  105264892216487825491794093685152709920206875454590746656, 766258001078214640771833971227747448256905794491778113, 2873471523295454258919102219035568846984042458076741678, 102966113828614465441650330168477025735639839733247377439,
  2969253956123510728960699328943811556372336642534736948, 392324846325509821640026338971943529040147274193845747744, 3160818821779623669033509034272372638894389930537386005, 103253461127098636898770740196769105476754408141631717410,
  2586122763287346432426072032120705707560017157421859895, 102677269929350098182137827471251457652486886644424441884, 2017386799460536804062066430622606595769439944803746865, 3256601254607680139069913847322005165407088920619319318,
  103349243559926691327159674155914789542698797650255282223, 2394559359155171908742270450635060637034005488185511949, 4501755366545542305980375417970615993111092254803230747, 392707977518146308243693298666337739787304865492136100925,
  3160818821779623669033509034272372638894389930537386005, 104402850321615132212962753986372438348982640949664350242, 2586122763287346432426072032120705781348413806534722627, 103922422556303637303224754403011108888047008794185367580,
  2017392645578589513378834094025075263640955546377323608, 3256601254607680139069913847322005165407088920619319318, 104498632753863378155178900482241418059413712237542309935, 2586122763287346432426072032120630315717845297920544780,
  103922422556303637303224754403011108888047008794185367580, 2017386799460536463774508163578065807134657591025534040, 3256601254607680139069913847322005165407088920619319318, 104498632753863364884166590565641342987804022398582063151,
  2681906657617040233365395048856304631905723762132717580, 106510025820503926285136429799824952176127735919995125789, 2107212151570227620557420987224307849427169104550167615, 4501755343085153252875078930734369561187379653606113303,
  393469824639911475238072313188593433817923949735727727677, 2298776926327115438700672627673431372786074000690319369, 3258153369681037756809683398816494880666317534233559065, 392899543845325335350261837855761739287369620066578923567,
  3065036388951567198997104221221531205008820384990302212, 104307083964970578607859926912969352884310387169515667489, 2394559359155171908742270455580851686050224530650891340, 4501755366768549757965681649385973175837575869863034907,
  392707977518146308243745222427204712947981944151651124295, 3160818821779623669033509034272372638894389930537386005, 105360660034321804974334354026113068039939503468286246946, 2394559359155171908742270450635080946900919526621971533,
  4501755366768549757965681649385973175837575869863034907, 392324846325421649374641044651992972070662161091442508871, 3160818821779623669033509034272372638894389930537386005, 105360660034321804974334354026113068039939503468286246946,
  1819851609318815998854491513397081826960806789363008589, 3160818821779623669033509034272372638894389930537386005, 103253461127098634857076541206439525152965566544428859426, 2681906657617040233365395048856379839281593793901298743,
  105839540021853814607799216468382913837444385574636879901, 2011428257262834905114572563588472931206675049418916914, 3256601254607680139069913847322005165407088920619319318, 103349243559926691327159674155953475168926465783845879855,
  2777689090467397448600330485047472876690789634448953357, 102870378163838455111301355586875947781490588252867854366, 1819851608471762353433126779012721691311662348373328956, 3160818821779623669033509034272372638894389930537386005,
  104402850321592831467764223363230902630709992588158369826, 2681906657617040233365395048856379913069977455033058371, 106510025820503926285136429799824952176127735919995125789, 2011428257352039587310144987916208282848589365622342719,
  3256601254607680139069913847322005165407088920619319318, 104498632753863378155178900482241418059413712237542309935, 2777689090467397448600330485047472876691915555830566924, 104115541021593360812618839103035480030142768796818931742,
  2011428166118672514981594222459676139789856554182444096, 3256601254607680139069913847322005165407088920619319318, 104498632753863364884166590565641342987804022398582063151, 2777689090467397448600330485047472876690789634448887820,
  104115541021593360812618839103035480030142768796818931742, 2107212060649072682394172066148918940915898194595152960, 4501755343085153252875078930734369561187379653606113303, 393469824639911475238072313188593433817923949735727727677,
  2202994493499117178123199156799975689328576581829988361, 103922422556303279326096868885181408627939099801988694040, 393186891076461249496782740090647266106170456290811117602, 2394559359155171908742270450635060635893732790917989469,
  4501755366768549757965681649385973175837575869863034907, 392707977518146308243745222427204712947981944151651124295, 3160818821779623669033509034272372638894389930537386005, 105360660034321804974334354026113068039939503468286246946,
  2586122763287346432426072032120650607136889341265839181, 104880232269344821242522390504364686761554795063232233500, 392702014591399094919009495493702920161124122285658670172, 2681906657617040233365395048856307804746812846680309783,
  106893164320736771808807121562046204911147922223158657053, 1819851633024885879598183675977873851409811719712277577, 3160818821779623669033509034272372638894389930537386005, 105360660034321804974334354026113068039939503468286246946,
  2011679635543069850278595626949407137978405419811079245, 3256601254607680139069913847322005165407088920619319318, 105456457081920926556216102436915082354686481992467808303, 1457604942374269161484
]

theorem checked1 : cliqueCoverage plan 34428174399 68719244287 partition1=true := by decide +kernel

theorem covered1 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428174399 x) (xHi : packedSubset x 68719244287)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked1 h (by decide) F loX xHi correct sorted present noClique absent

private def partition2 : Array Nat := #[
  2202994493499058628335173232629905738023644938923474956, 107178975580643293150108356317875815643128920436628848664, 394527826135952926552916133851810494971350026011760590882, 2969253956123510728960699328943736182678527875341094913,
  103061905030452361895936440372716133711225355499573674016, 2298776926327115438700996438117000000728004213008827445, 3258188445720333698479720287252480071458789276614590489, 392420640450328675671799999494303917976691319157429305391,
  3065036388951567198997104221221531205008820384990302208, 103157678694471285094070951141199348461518812379489632289, 2107212060648698350751047561648653655788385550530118753, 4501755343085153252875078930734369561187379653606113303,
  393469824639911475238072313188593433817923949735727727677, 2873471523295454258919102219035568846984059968926322697, 104211285455959018927217888050675111331167493688135778335, 2202994493499058634047020735257606147602769334730032180,
  103922422556303279326096868885181408627939099801988694040, 393186891076461249496782740090647266106170456290811117602, 2298776926327115439594071492861035064119657276057718785, 3258138754664664447780501361968167717836120974908129305,
  106993344502532941809907128425034393830145831328164937775, 2681906657617040233365395048856304630755317969926423637, 107563631119865598184338898386424465178981120589113983005, 2107212151949346754364913888372213237196118780367471689,
  4501755343085153252875078930734369561187379653606113303, 394619210910800284893140194501044550371893274998737077319, 2777689090467397448600330485047472875543216223119740950, 105073366811375559441010213259234565474387556513940963358,
  2202994493500447682219721810448813436515503882887693386, 104880232269344459862570835777150351867700811753353445400, 393282689586008026376266247470887760735017497602108096546, 2777689090467397448600330485047472875543198596376891400,
  105073366811375559441010213259234565474387556513940963358, 2202994493500445980771542078471404313399043240894334026, 104880232269344459862570835777150351867700811753353445400, 394432045165139432379848484954649126189820341408356040738,
  2873471523295454258919102219035568846984042458148835329, 105169109784261884372728543043445998526700754784820920351, 2304729622519651602146150463635449535477338826794665035, 2969253956123510728960699328943736182678527875085176832,
  105264892216487829915464863657352734944076772067577495584, 2011428166118310433285689633903441479183680931457926197, 3256601254607680139069913847322005165407088920619319318, 105456457081920926556216102436923544835423784396690751535,
  2107212064485817258823206266879205483419644137323433996, 4501755343085153252875078930734369561187379653606113303, 393469839255150855999206225076897133802693353113443763271, 2107212060648698350756239857174876763438076534441512969,
  4501755343085153252875078930734369561187379653606113303, 393565588072928332295113919874630516793228959383925425247, 2873471523295454258919102219035568846984059968926322699, 103540799657487324781136894875475172730439776759164436511,
  2202994493499058634047020735260024017697468524210226228, 107178975580643293150108356317875815643128920436628848664, 393282673508999391855499976892261749092036332137558769698, 2298776926327115439755032695475614720604102662263541761,
  3258188445720333698479720287252480071458789276614590489, 106993345964056890434922912052829759040836088558922956847, 2681906657617040233365395048856304630755318128840279125, 106510025820503926285136429799824952176127735919995125789,
  2208948651193233164782739013498004783939013449435055167, 2777689090467397448600330485047472875600355570109386752, 104115541021593360812618839103035480030142768796818931742, 766258003397865096283005633250704407077348115597231168,
  2969253956123510728960699328943736182678527875073900553, 105264892216487829915464863657352734944076772067577495584, 2394559359155171908742594815697528192514280955415626852, 4501755366768549757965681649385973175837575869863034907,
  106227112808842046187991881043026495190762019212595758151, 3065036388951567198997104221221531205008820384990298131, 107850979903222946592849950491264186664828434863869788193, 21269369248265515325460843779712474045311879492102063180,
  3160818821779623669033509034272372638894389930537386005, 105360714109882386217742328117049016142261593892597989410, 2394559359155171908742270450635080946060998200413127757, 4501755366768549757965681649385973175837575869863034907,
  2113169232489300645826361031052523981825240710126961735, 2586122763287346432426072032366117647795352240213397504, 104880232269344821242522390504364686761554795063232233500, 1821459285027673683610240970983224821445946673883317347,
  3160818821779623669033509034272372638894389930537386005, 105360642496302157003499336136492213044393630751903383586, 2304729622518265292821773927107429855701498779256292429, 2394559383196761543142210301181558852226994207926587392,
  2873471523295454258919102219035568846984043330026672128, 105169109784261884372728543043445998526700754784820920351, 1819851609296515259377960131344651615617209970476778571, 3160818821779623669033509034272372638894389930537386005,
  105360660034321804974334354580710205639789866623093899298, 2304729622518265292821773927107429855701498774961259597, 2394559383196761543142210301181558852470470062781304832, 2873471523295454258919102219035568846984043329969590272,
  105169109784261884372728543043445998526700754784820920351, 37436818707097794330937016818058370548811
]

theorem checked2 : cliqueCoverage plan 34428176447 68719246335 partition2=true := by decide +kernel

theorem covered2 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428176447 x) (xHi : packedSubset x 68719246335)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked2 h (by decide) F loX xHi correct sorted present noClique absent

private def partition3 : Array Nat := #[
  2011428166118310773567969244062413208179379959684202507, 3256601254607680139069913847322005165407088920619319318, 103349243559926691327112943484255676972958110544814407727, 2777689090467397448600330485047472876690789634449805325,
  102870413241126592784089111808015033994354273478045007902, 2107212060649072682394173175344403804317261029296047161, 4501755343085153252875078930734369561187379653606113303, 393565588072928332295113920587683979587631227663997338728,
  2394559359155171908742285984295793534310306863474872330, 4501755367504474349517192213056651878834971799560388635, 106222729765164078124807555866734543734759095035409007720, 2777689090467397448600330485047472875543198596307157000,
  104115570252585039474214023378629158354893557982616813598, 392318892167549066191170627749597398961792478020296246336, 3065036388951567198997104221221531205008820384990298327, 104307050350209909142366912151684128806117294352774594593,
  2394559359155171908742270451964899496051808646095111277, 4501755367504474349517192213056651878834971799560388635, 392414673139055281329747755768314406414409644630631777384, 392318895090552341533535682287686386485707513266511609880,
  2298776926327115439718451948571174518158513129632760942, 3258201599235069676605984120415974518005966180007477273, 106989003842670082639758009083536762592588561907299385391, 7526799959044638113501687514197
]

theorem checked3 : cliqueCoverage plan 34428175423 68719247359 partition3=true := by decide +kernel

theorem covered3 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428175423 x) (xHi : packedSubset x 68719247359)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked3 h (by decide) F loX xHi correct sorted present noClique absent

private def partition4 : Array Nat := #[
  45
]

theorem checked4 : cliqueCoverage plan 34428043327 68719116287 partition4=true := by decide +kernel

theorem covered4 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428043327 x) (xHi : packedSubset x 68719116287)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked4 h (by decide) F loX xHi correct sorted present noClique absent

private def partition5 : Array Nat := #[
  2298776926327115438700675559116652643856644126121197580, 3258213291248168323829329749894636248270123427467821081, 2681906657617420334569128797317395921848001322149806127, 109479316337584511062314306493425015322076803218695651357,
  2873471523295454258919102219035568846984059990401617930, 103828244876915711643939514994464682850763719234757328927, 2011428166921125031519891247156038088143460698314638427, 3256601254607680139069913847322005165407088920619319318,
  103349243559926691327159674155914789542698797650255282223, 2777689090467397448600330485047472876690789634448953369, 102870331395786060522407973068961300860433959263026479134, 1819851608472778776863119622217593901099436590117422140,
  3160818821779623669033509034272372638894389930537386005, 110053927629316322714909202608860850359095094169608060962, 3065036388951567198997104221221531205008837921609745534, 2017392645645493435027451055828197600000995964479016967,
  3256601254607680139069913847322005165407088920619319318, 110149796289402958093812688316090311645129740511671353391, 2681906657617040233365395048856304631906837013360873486, 109862448967747935348190054454861673693898287037739302941,
  2107212151659432983328112084887347706383853397714404415, 4501755343085153252875078930734369561187379653606113303, 393661472812432057835555086927225819027826607065126798458, 2586122763287346432426072032120630978649117813151109129,
  109765061805854859332940334621267933916444505035371249692, 2017386799460536463784897431828050427344899724084708475, 3256601254607680139069913847322005165407088920619319318, 110149796289402932572635169245705551892034183129055494191,
  2202994493499058628335170222004460451627427002917130254, 110531309576287425027767240439767116982294912266405478424, 393186894000936395800327816229556704798210833359477604386, 2969253956123510728960699328943736182678527875341357076,
  105264892216487840804806950642037121690505409516447793184, 2298776926327115438700996755052619390103897134873183297, 3258239598277640280081857416221625141364477234253594649, 393091105787978192004057008677070503668042983320827592751,
  3065036388951567198997104221221531205008820384990302212, 104307083964970578608062431164913799503435601569074249761, 766258001078237099231425505438308570292113482279355524, 2873471523295454258919102219035568846984042458079166473,
  103828237569407524989424923976067115637380142796938149919, 3160818821779623669033509034272372639208802277074011227, 392803761412474992767381567201815154960091594536614563855, 3160818821779623669033509034272372638894389930537386005,
  109191952962403915523105589645894796917171550421917827106, 2394559359155171908742270450635136139559751019654612105, 4501755366255632618399477317130651655566663555225485339, 392324846325466255288594643596554219475317293181565994032,
  3160818821779623669033509034272372638894389930537386005, 103253461127098636898770742732070305933213211135038128162, 2586122763287346432426072032120705707560030145403749431, 102677269929350098182137827471251457652486886644424441884,
  2017386799460536804124373992925024527311805900754388049, 3256601254607680139069913847322005165407088920619319318, 103349243559926691327159674155953475168926465783845879855, 2394559359155171908742270450635060636205624631726051353,
  4501755367905887763090743429604294807742642306668036123, 392707999440670868888108155752602301275614635077011702906, 3160818821779623669033509034272372638894389930537386005, 110053927629383224950504791309158956943339535512367988770,
  2586122763287346432426072032120705781352635931185513598, 109765061805854859332940334621267933916444505035371249692, 2017392645623191003786284608558131320396494402448458835, 3256601254607680139069913847322005165407088920619319318,
  110149796289402945843647479162257269930859287801027493935, 2586122763287346432426072032120630314888338550144176142, 109765061805854859332940334621267933916444505035371249692, 2017386799460536463784897431828050427344899724084708435,
  3256601254607680139069913847322005165407088920619319318, 110149796289402932572635169245657194859249597962067247151, 2681906657617040233365395048856304631077342905673256974, 106031210115583213202294186886985900734851439232280297501,
  2208948651193233164782739172025657524182852106694165567, 2777689090467397448600330485047472875591629845831356416, 104115533715445519615214620929162908633483813775201992734, 766313538163121887751118101039698939244344806080775232,
  2969253956123510728960699328943736182678527875073900553, 105264892216487825492100439199806265838648075086878277664, 2394559359155171908742593785731415267267404771874833473, 4501755368084293724678988414736580553923829198715879451,
  110441475545933327458363541118276776290917535163948074114, 3065036388951567198997104221221531205008820384990298131, 104307083964970578607828777806279732260151729234259345441, 18300157676336217991206261210757291308128326243703915652,
  3160818821779623669033509034272372638894389930537386005, 110724394427352415978588568145841501720376328209375887394, 2394559359155171908742270450635081757717737439337776261, 4501755368084293724678988414736580553923829198715879451,
  2113169232444699496002439766577474264490540001876378754, 2586122763287346432426072032328640947387298735797506048, 110531309576287806484378443502350796215250734050608742428, 7568381869346798781622906176755932543410652232655897686,
  2298776926327115438700675559116652643856644126123294733, 3258251290290738927305203045700286871628634481713938457, 393091107249836635813535472297729290803289899890666766383, 3065036388951567198997104221221531205008820384990302213,
  107851003286936949447996155492976074409016919034865778721, 2202994493499058628522092989479442145793537308508357772, 102677269929349744628680711925621782416248874265214517272, 393282673508999391855499976892261749092032109811044646946,
  1819851608471443488574209533015388330025171253235945473, 3160818821779623669033509034272372638894389930537386005, 110053927629316322714909199835875162359843278395569799202, 2681906657617040233365395048856379913069977455033058430,
  106510114972103803470531170332970372354732295207962673181, 2011428191631743487240398589881774245069031636583056447, 3256601254607680139069913847322005165407088920619319318, 110149796289402945843647479162263314559957360946901024815,
  2107212064485818619952674267545709467762400554885124108, 4501755343085153252875078930734369561187379653606113303, 393469910869823821728260293548832029734238222095019541626, 2586122763287346432426072032120630978649105155689025545,
  109765061805854859332940334621267933916444505035371249692, 2304731084021292016805862430769980217529947197404021848, 22610295539037280465801694329212905282390629163684401153, 16474606237125098128001031516994820118857032537078235159,
  2681906657617040233365395048856304630755317969928912903, 106893250549333374332385641094104890001929381206602678301, 2208954497199784189806246433009443287523803721152201801, 2777689090467397448600330485047472875591629863011225604,
  105073356582179842091403097273252932180088590270359076894, 2107212060649087639350464245866061041509962840944608330, 4501755343085153252875078930734369561187379653606113303, 393469921100491388260887359379173766008700160597660140674,
  2304735468524814621288244700718846142884895893778534409, 2394559363170693715991178720748987754203784147535204356, 2873471523295454258919102219035568846984043196886355972, 105169109784105799232998477016895919461251317849911197727,
  115459632885743792525277255945460480301213920855115
]

theorem checked5 : cliqueCoverage plan 34428305471 68719375359 partition5=true := by decide +kernel

theorem covered5 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428305471 x) (xHi : packedSubset x 68719375359)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked5 h (by decide) F loX xHi correct sorted present noClique absent

private def partition6 : Array Nat := #[
  2394559359155171908742270450679790909655803569881088013, 4501755368374203412259886515576544891468257898293624859, 392803761412476006808840185004502384599600344081143694479, 3160818821779623669033509034272372638894389930537386005,
  111969601130223339078880094266466300201183654743123099682, 2298776926327115438700675479888565633269020814990836882, 3258258597798925581819794064124450453043732761376653337, 392420640450596284614182366972002346595963099495504216111,
  3065036388951567198997104221221531205008820384990302208, 103157678694471285094070954944151149146220527668481359905, 2202994493499058628335170223344025707774893309671113825, 109765061805854480598588066926191962390485542705313677336,
  393186894000780288201961537303164584282966746027195826210, 112165513939076144996523128381627912266010782976521535511, 2107212151659433323636205974756233052854184276949664891, 4501755343085153252875078930734369561187379653606113303,
  393661472812432057835742009614133072822453704932978721914, 2777689090467397448600330485047472875543216167090917385, 104115592175511012851331349076556217284804600012503711774, 2202994493500447341937354810270099104584664292542579776,
  109765061805854480598588066926191962390485542705313677336, 393186894000780288201961534688635221312243605440245465122, 2681906657617040233365395048856304630765451073458081800, 109862448967747935348190054454861673693898287037739302941,
  2208948651193233164782739172025657524182852106694165567, 2777689090467397448600330485047472875591629845831356416, 104115592175511012851331349076556217284804600012503711774, 862040433906658697990541253897782760748788731713160256,
  3065036388951567198997104221221531205008820384990298131, 112256904583212377060630202868782913909344834882866642977, 2586122763287346432426072037071257307822729128757757060, 110531309576287806484378443502350796215250734050608742428,
  1825851164305490895247791648558473905200134296196154467, 3160818821779623669033509034272372638894389930537386005, 110724448502912997221996542712146424908284444194951331874, 2681906657617040233365395048856379931517284482991916165,
  107563717348462200707917417918483150269762579572558004253, 4310156887914204146318664341697110421620340701004432457, 3065036388951567198997104221221531205008820384990298131, 103157712309321161964127517395077953131608571344901505057,
  18300151830329667306465120395351456403313540524979586180, 3160818821779623669033509034272372638894389930537386005, 110724376889332768007753550731589621810416481054256726050, 2298776926327115438700672627673451812091239242017604741,
  3258239598277640280081857416221625141364477234253594649, 394240477443627608647825768947433235555757037525026340911, 3065036388951567198997104221221531205008820384990302212, 104307083964970578607896277665440685019322625686539206689,
  2394559359155171908742270452018147553900329393319117956, 4501755368084293724678988414736580553923829198715879451, 2113179462956160812322867192371303278471677593405031554, 2586122763287346432426072032328641021174275047815581700,
  110531309576287806484378443502350796215250734050608742428, 863713878058535026305137932973329865078668573102638179, 2298776926327115438700675559116652643856644126125522989, 3258258597798925581819794064124450453043732761376653337,
  393091107249769733577939880428304683648471954827623989295, 3065036388951567198997104221221531205008820384990302213, 107851003286936949448022117373409561118482666859115184161, 2298776926327115438700672629057726312732798467175482513,
  3258258597798925581819794064124450453043732761376653337, 392420641912097921945085285175687179146225422488050794543, 3065036388951567198997104221221531205008820384990302208, 103157678694404382858475363074726541991402582583963418657,
  2394559359155171908742270452018147203412754990036550753, 4501755368374203412259886515576544891468257898293624859, 2113169232467003983902001185265207878125729108851688591, 2586122763287346432426072032328640947387298735797506048,
  111776462203241345605465370434110447450810856200369668124, 767932907512642649747265646894796590043458386405753952, 2969253956123510728960699328943736182678527875073900553, 109958145195150228338919749564506734209197764618565517344,
  2394559359155171908742593785732624193087019370984309825, 4501755367905887763090743429604294807742642306668036123, 110441477007434964789230112689354728573178355230948131962, 3065036388951567198997104221221531205008820384990298131,
  104307107348773765047450916100036159307204941759285166113, 18300157676336217991206261210757291308128326243703456893, 3160818821779623669033509034272372638894389930537386005, 110053927628580398123357688876063671085524194498152693794,
  2394559359155171908742270450635081757727307588545938558, 4501755367905887763090743429604294807742642306668036123, 2113169232444699495966093133970592446962534884727522426, 2586122763287346432426072032328640947387298735797506048,
  109765061805854859332940334621267933916444505035371249692, 1821523591857940899529145457148887445516285289225454675, 3160818821779623669033509034272372638894389930537386005, 110053927627710669060614994573543778072890908399419457570,
  2202994498250505027197897251873338158936830267012023422, 22418733596429044358506578255895073399586754483923193856, 2681906657617040233365395048856307803920982753851015192, 106031210115583213202294186886985900734851439232280297501,
  766258026657556970585684906244825454683747279576237119, 2969253956123510728960699328943736182678527875073900553, 105264892216487829915771209172006290862517971699865026592, 2394559359155171908742594894925690706779181739434837140,
  4501755368084293724678988414736580553923829198715879451, 110441475546223241229332842270479851957804881895420527746, 3065036388951567198997104221221531205008820384990298131, 107850979903222946592849955165725775006440959906588786721,
  18300159137837855662391546414608750002050572451464938628, 3160818821779623669033509034272372638894389930537386005, 110724448502912997221996542712146424908284444194951331874, 2394559359155171908742270450635081757717737443633529989,
  4501755368084293724678988414736580553923829198715879451, 2113169232489304729505537143169136688321142924243043458, 2586122763287346432426072032328640947387298735797506048, 110531309576287806484378443502350796215250734050608742428,
  1821523591099716243400953932263082914142501963110614115, 3160818821779623669033509034272372638894389930537386005, 110724376889332768007753550731589621810416481054256726050, 2202994518834092845441662411510806124591267941327635589,
  110824570110130007875053722383466756716943108957997109248, 2681906657617040233365395048856307803918449479060619288, 107563717348462200707917417918483150269762579572558004253, 862040459463300785493986983868766385946888328129938505,
  3065036388951567198997104221221531205008820384990298131, 104307083964970578607896277665440685019322625686539206689, 18300157676336217991206261210757291529489255128218535044, 3160818821779623669033509034272372638894389930537386005,
  110724394427352415978588569175807614405812716925447241762, 2586122763287346432426072032120651417953707253981643909, 110531309576287806484378443502350796215250734050608742428, 2304741314532753333136675004886478967362285308035531875,
  110824575956136558559795185894958412440131595689468170248, 2011679570002566681586823522617090797405918466181431319, 3256601254607680139069913847322005165407088920619319318, 110820273319043228091033736438300260178296372405423177775,
  2586122763287346432426072032120630314888325725176664078, 110531309576287806484378443502350796215250734050608742428, 2304731084021292016816247579092649953381147716507731043, 110824570110130007875054045079552577664703538337928515585,
  2011679548638451420265018870387857296427684832615071767, 3256601254607680139069913847322005165407088920619319318, 110820273319043228091033736438300260178296372405423177775, 1457617327273049264142
]

theorem checked6 : cliqueCoverage plan 34428307519 68719373311 partition6=true := by decide +kernel

theorem covered6 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428307519 x) (xHi : packedSubset x 68719373311)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked6 h (by decide) F loX xHi correct sorted present noClique absent

private def partition7 : Array Nat := #[
  2298776926327115438700675559116652643856644126123294733, 3258258597798925581819794064124450453043732761376653337, 393091107249769733577939880428304683648471954827623989295, 2394559359155171908742286538898975781706894617044385814,
  4501755368374203412259886515576544891468257898293624859, 110437143655102583831050786880945961965266811133744907407, 2873471523295454258919102219035568846984042458079100937, 103828142571399695275632697148170130383690949269833908255,
  2107505913420245907120179550388350861819035868598699060, 392318895090552341512387474063397809100533891810482716695, 2107212060648698350558945570229146103476234116411163790, 4501755343085153252875078930734369561187379653606113303,
  393469910869823821728431639345163679045979728473883804794, 2202994493499127726897342893331318067735113368567418889, 109765061805854480598588066926191962390485542705313677336, 393186891077777013540155701133479406393183867871777718306,
  2873471523295454258919102219035568846984042458151715968, 104211285455959039684442270227995127072015039405653753887, 2107505913531749633138794150387494647078556483180364891, 392702018975858016707771256994947503238642716449532280855,
  2586122763287346432426072032366063599982490791487996138, 109765061805854859332940334621267933916444505035371249692, 863713878815749724415038784226388327924417517705954392, 2586122763287346432426072032120630314566032105067642925,
  110531309576287806484378443502350796215250734050608742428, 393947167218664844472938163148591291559824770042591511651, 2681906657617040233365395048856308376599538306374500375, 107563717348462200707917417918483150269762579572558004253,
  2011428191630728084725007319414165075471557409943192649, 3256601254607680139069913847322005165407088920619319318, 110820273319868355663379369494537081754384361781144453167, 392797798485682797835426632094423524492903530455257190424,
  392797799856264682893303651372296721086497858078202200089, 2969253956123510728960699328943736182678527875087205509, 105264892216487829915771209172006290862517971699865026592, 2107212060648710600729424744782988920864260550293718118,
  4501755343085153252875078930734369561187379653606113303, 393565702071795502231146353017109098901308251127544939650, 2300434360059386748925860369331239647159393415793868824, 2300434360037086003722137449331165152561738836472823833,
  392318894999743706724794372743945619836247964918023716889, 110820299693130676070999089104207177176559192987951236229, 2681906657617040233365395048856304630755317969937236190, 107563717348462200707917417918483150269762579572558004253,
  392893579457009216655473015357236502664119591863654679625, 392702017423436626763549613559413714575665442349412384990, 2298776926327115439754799848833491841770288533446328345, 3258239598277640280081857416221625141364477234253594649,
  107084773121961110893643022915429151747817962415748939823, 2969253956123510728960699328943736182678527875073901697, 105264892216487829915771209172006290862517971699865026592, 392893579366044862870870368422106221990860767037585884225,
  392702017423436240522927520763142006118213580653020446745, 110818998956762654548196100086338178709927537856607420441, 2394559363861021172098304374417233019425049607769948183, 2681906657617040233365395048856308375767503214429339675,
  107563717348462200707917417918483150269762579572558004253, 4310156887913188047702946967275489229868928986597950537, 110
]

theorem checked7 : cliqueCoverage plan 34428311615 68719377407 partition7=true := by decide +kernel

theorem covered7 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428311615 x) (xHi : packedSubset x 68719377407)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked7 h (by decide) F loX xHi correct sorted present noClique absent

private def partition8 : Array Nat := #[
  2107212060648710941011700948132236286024341085571842059, 4501755343085153252875078930734369561187379653606113303, 394906612285670162438505780203221492093902646675188614295, 2873471523295454258919102219035568846984059990401617930,
  103828244877763152892213621669551799860324409916990160927, 2011428166921125016213000108195421173649823759870592091, 3256601254607680139069913847322005165407088920619319318, 103349243559926691327159674155982491288611856476129394735,
  2107212064485817258823206266879205483419644137323499545, 4501755343085153252875078930734369561187379653606113303, 394715104418399483448595175426205007737555172065173177495, 2586122763287346432426072032120630314566037027168456714,
  112542709973674292756903479315193309749617085215607160860, 2017392646091506652955427694530381404131398668305499244, 3256601254607680139069913847322005165407088920619319318, 112831640101892066301493104354627895903595578180530274351,
  2681906657617040233365395048856304631077343025932341262, 108425776781733647139814308632665917607690673526283304989, 2208954497199784870370980433334232632937182920305542207, 2777689090467397448600330485047472875591629863011225604,
  104115570253633174498544966390004975284131897869963558942, 1819904222553021968269542928488608456031855139836593216, 3160818821779623669033509034272372638894389930537386005, 110053927627710669060614996554282899778268172608638746658,
  2202994497626084161639039803910338047302676144844571774, 111686598851867070357880292587400583345378308351118020608, 2681906657617040233365395048856307803920982753851015192, 108425776781733647139814308632665917607690673526283304989,
  4310153964909924955539362406563765069603385937164764223, 2873471523295454258919102219035568846984042458076741640, 105169109784261904449388191378886669489159856380453060639, 2304735468526202286887292467462513117773153738682336331,
  2969253956123510728960699328943736182678527875085176836, 105264892216487829915771209172006290862517971699865026592, 2298776926327115438700763266033330245896350695082427457, 3258239598277640280081857416221625141364477234253594649,
  2208961895872415069031120064544767521288335831433609263, 2400516439852621085738087712998231162229387561287553032, 21748272643305381677842731458954677513386617653252395012, 3065036388951567198997104221221531205008820384990298303,
  104307083964970578607896277665440685019322625686539206689, 766258001078237099231425505438253487476076904913896580, 2873471523295454258919102219035568846984042458079166473, 103828237570254966237699030651127636278909311637327446047,
  2304736930027839958072576641349068291881513622910141531, 2969253956123510728960699328943736182678527875087011845, 106797367297378949200894125678988916103423868484303519776, 2202994493499058628335260939588895780647292386221294694,
  112542709973673904154362570912901897785794507364271456280, 393378472018323157879982392025665755679034741056621969442, 2298776926327115439739455804900010237718511173275881473, 3258270289812024229043139693603112183307890008836997145,
  110345681421470287641726360100385089057851438846216437807, 2969253956123510728960699328943736182678527875073901697, 103061909414957276951477265896294754410661257275456421920, 112931752940322242726482057445735786823438345210812564533,
  20982019026843586844446554019811745887143740552607367190, 2681906657617040233365395048856308320429816817718460440, 108138433867821292978872118565075234635762159940873879581, 862040459463312354866001234026378687624760367198766130,
  3065036388951567198997104221221531205008820384990298131, 104307155578327796967377026540715722548931805800388755489, 20982024872851523493333368508270332619268792665748931709, 3160818821779623669033509034272372638894389930537386005,
  108521432088517336092146446262747769465098060599403675682, 2586122763287346432426072032120651417963277403189806234, 112542709973674292756903479315193309749617085215607160860, 2304741314532753333136674450280878886779123305681978476,
  111686604697873621042621756097730461355917136445696446472, 2202994493499126690816366076638778859367589445249794071, 112542709973673904154362570912901897785794507364271456280, 108717409228174084290234354486806663800651369098693771298,
  2777689090467397448600330485047472875543198596379772032, 104115570253633174498544966390004975284131897869963558942, 2400512055347708072182555831285791818503271877591696448, 2298776951840554596496385912499728633218587406087622657,
  2394559359155171908742286297666366072339521352912015360, 4501755368552609373848131500708830637649444790341468187, 110437143588847065422587071077853015086123088590496597143, 3065036388951567198997104221221531205008820384990298131,
  104307050350209909142366915875407766976554390573245661217, 2400512055346321767671438482615985304392795476281132157, 2107523386390006082789191213754331216647174068581830657, 2586122788756183419244089771762912239330946357487206423,
  2586122763287413133710298996992811401826746207141957632, 2777689090467397448600330485047472875599498561000902656, 104115570253633174498544966390004975284131897869963558942, 766313538163121887750882789749702892888686224699819072,
  2969253956123510728960699328943736182678527875073900553, 105264892216487829915771209172006290862517971699865026592, 110824583263644746915721612785725568885796169933310395457, 20982024872850136168011496479736913434463371395568435222,
  2681906657617040233365395048856308320165511831767023640, 107563717348462200707917417918483150269762579572558004253, 862185148125396544882888277157417641061498436188767305, 3065036388951567198997104221221531205008820384990298131,
  104307083964970578607896277665440685019322625686539206689, 2400512055346321767707784560625729097792508950586131588, 2108872352267458034991509476014176516975728729566547969, 2586122788555476712457314163478210442500579441361027095,
  2586122763287413128834732246828608258636610115349647360, 2777689090467397448600330485047472875599494528026152960, 105073366812691303407723524699046761194069727861886877726, 4310162710593169803487701359271531329371099279448015946,
  95
]

theorem checked8 : cliqueCoverage plan 34428306495 68719378431 partition8=true := by decide +kernel

theorem covered8 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428306495 x) (xHi : packedSubset x 68719378431)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked8 h (by decide) F loX xHi correct sorted present noClique absent

private def partition9 : Array Nat := #[
  45
]

theorem checked9 : cliqueCoverage plan 34427977791 68719312895 partition9=true := by decide +kernel

theorem covered9 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34427977791 x) (xHi : packedSubset x 68719312895)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked9 h (by decide) F loX xHi correct sorted present noClique absent

private def partition10 : Array Nat := #[
  45
]

theorem checked10 : cliqueCoverage plan 34428108863 68719181823 partition10=true := by decide +kernel

theorem covered10 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428108863 x) (xHi : packedSubset x 68719181823)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked10 h (by decide) F loX xHi correct sorted present noClique absent

private def partition11 : Array Nat := #[
  2202994493499058628527285284953681332498782341976293387, 113308957744106848583541744426477052377603876925363257368, 2586122789268111023404093294163964310160989289001713698, 106797517832984230686546697080677388372888578816682557468,
  2586122763287346432426072037055541050803419780999283814, 113404738715411357961988984885473066372399485425981128732, 868022451475412016067267210135159920977338217389425825, 2969253956123510728960699328943736182678527875073900589,
  103062059952123628976310818743326270202406107584328171552, 2394559359155171908742593468795795638087216926519395381, 4501755369020925023017274586681080721375060381967056923, 115038934400022189234810975254893994215099569807953888429,
  2681906657617040233365395048856304630765451073385463816, 109862448967747935348190054454861673693898287037739302941, 2208948651193233164782739172025657524182852106694165567, 2202994493499058628335170221958523760521742112909692928,
  115128796198885091602842281521218044533151129632956284952, 394432064167002331657740085431985788683307346720778551330, 3160818821779623669033509034272372638894389930537390100, 394240496443416519566036483856326094886260655468150460435,
  3160818821779623669033509034272372638894389930537386005, 115417835939949042984758279523261559098812954433167491106, 2586122763287346432426072032120652304241284828054029494, 115128796198885489393007096788847970008088108142033698844,
  2017394107124828675033881732328646758822839088920986803, 3256601254607680139069913847322005165407088920619319318, 115513612527350369506344799245838421678097599355564458031, 2394559359155171908742270450678581984172006184671907866,
  4501755369154729494208458325530295031010950551002939419, 2113169232467003984561432948275770722799030966527657138, 2586122763287346432426072032328640947387298735797506048, 115128796198885489393007096788847970008088108142033698844,
  768003058833009196337301089269952832728613782817408179, 2107212060648710941011700948132236286042918575766306861, 4501755343085153252875078930734369561187379653606113303, 2396262034543406244343699722571795946997043487377065145,
  114076876037116025514532595282350286865234661281703395355, 2202994493500447682219721806909080241557922374234604706, 115799262998013917978374058345596304800984327998911610904, 393278414696171945401917160548672438271966103439498215458,
  2777689090467397448600330485047472875543198596382920712, 113597982872339542043597516466567783919437885613648314398, 2202994493500445980771541206976125592582234581945812131, 115799262998013917978374058345596304800984327998911610904,
  393378472021266897420354831714046413927071309230194491426, 2873471523295454258919102219035568846984042458154864641, 113693746305646704196397791181395974787863393409186136095, 2304729622519651602146150463635449756866134159205401652,
  2969253956123510728960699328943736182678527875085176832, 103062070182791199592409363582372411044598745845840543776, 2011428166118310433285696922935496269373015101614785589, 3256601254607680139069913847322005165407088920619319318,
  110149796289402932572635169245657194859249597962067247151, 2107212064485817258823206266879205483419644137323433998, 4501755343085153252875078930734369561187379653606113303, 393661472812432057835352587349742960012444154759905150074,
  2777689090467397448600330485047472875543203715980726281, 104115533715445519615214620929162908633483813775201992734, 2400512055347708072182555831285791818503271877591696448, 2298776952866388875628794577010371673760412035300855809,
  766258004111176563916419635841670206115727423590436864, 2969253956123510728960699328943736182678527875073900553, 105264892216487825492349669449015938450261254448739319840, 2394559359155171908742595687207315849422557885330949300,
  4501755369154729494208458325530295031010950551002939419, 115038962168820907804662309780221261665098147686870549682, 3065036388951567198997104221221531205008820384990298131, 107850979903222946592782459109516622931971778743300653089,
  18300159137837855662391546414608750002050572451468149941, 3160818821779623669033509034272372638894389930537386005, 115417716096814781850718979452886162537021946447111585826, 2394559359155171908742270450635082643161452981692007606,
  4501755369154729494208458325530295031010950551002939419, 2113169232489304729759963571417306441071679328027542706, 2586122763287346432426072032328640947387298735797506048, 115128796198885489393007096788847970008088108142033698844,
  1821593743178308126741031591374253859841104361086846038, 3160818821779623669033509034272372638894389930537386005, 115417644483234552636475987472329359439153983306416980002, 2202994519926829360169662945446056319951037655120676022,
  115517837704031792503776160154114578591775497519684390912, 2681906657617040233365395048856307803932241752919441432, 106318634873587257894090564985005166165826761344348454941, 4310155427481986486329737705809914795227749146658735177,
  2969253956123510728960699328943736182678527875073900553, 105264892216487825492349669449015938450261254448739319840, 115517839165533430174961768054051933552345127726513194049, 2400510593844684437059288189955640140907748549299994646,
  2394559359155171908742284078108784405370722321805217792, 4501755369154729494208458325530295031010950551002939419, 115034580520210656785520038265354021162084539883710710962, 2202994493499058628527285284953681332498782479415312463,
  116182386883230390192963645102383882096889012779457511448, 393282698356980345884002741839794881285626903230042538018, 2298776926327115439594071889001847727675065633800065032, 3258325826874242803354031433626755402062636934273630233,
  110345679960080166627564828187153216470679993598280204335, 2777689090467397448600330485047472875543198750923621553, 113597982872339542043597516783480433976495235987824115742, 2400512055347708072182555910512746329299272224734446755,
  2298776931100861561862906390871510639655611205465935873, 862040437585954304422653222969468794554369119838867456, 3065036388951567198997104221221531205008820384990298131, 104307155578327796967273178305928313082687242886705184801,
  18300157676336217991206261210757291271234838087694419069, 3160818821779623669033509034272372638894389930537386005, 110053927629383224950504791705299769514661223480087740450, 2586122763287346432426072032120652303406992941248152702,
  109765061805854859332940334621267933916444505035371249692, 2304738391529478671320453449194143798956023001158452312, 116092529377863051510402003800787600259078842492051329030, 2011679571229107667506007796583884753984685681872994327,
  3256601254607680139069913847322005165407088920619319318, 110149796289402945843647479162263314559957360946901024815, 2394559359155171908742270450678581984171993505733742604, 4501755367905887763090743429604294807742642306668036123,
  2400523747360810468363421948555743951728027548155118714, 110154104772501433206473610739376798697543974906470600713, 116092523531856500825660540289074639906283825055925993497, 2394559359155244730534688618501233098743824040664301592,
  113123313421472057363472663233455673591131481899385229312, 2394559359155171908742270450635060635883037450412426428, 4501755369154729494208458325530295031010950551002939419, 2113197001265721873816879375201091067164635240731509938,
  2586122763287346432426072032328641260981948061874327569, 115128796198885489393007096788847970008088108142033698844, 1821593743178311869841875424838819545856729270159213660, 3160818821779623669033509034272372638894389930537386005,
  115417716096814781850718979928255137622607972008375287842, 2202994519926831742146231946612438292550861348272604342, 115517845011539980859702585778441194327731597152091639813, 2681906657617040233365395048856307803932241774394277912,
  106893320701411966215974945120186532109683788515167305757, 4310156888983623817232655830266584997260223482906149961, 3065036388951567198997104221221531205008820384990298131, 103157712309321161964091175120020010022910573159588692001,
  2400512055346321762925679233143315384627003494336169141, 2107526289411813046711589286375692922818700704935710721, 2586122789648213227185314697472698003021465984714670103, 112452846622343230994078409788488677355953445510336745472,
  1819851608471443488573980565015986798647457877226685622, 3160818821779623669033509034272372638894389930537386005, 115417662021254200607311006391916327120136244738871197730, 2202994519926831061581497946279186300379483145933423798,
  115517843550038343188517300653817898129627225986386366468, 2681906657617040233365395048856307803932241770099310616, 106893320701411966215974945120186532109683788515167305757, 2011428192701163838724316375651498213479845662290478153,
  3256601254607680139069913847322005165407088920619319318, 115513612526525241933999166189496423555703137241643745327, 115517846473041618530887870903064490581176200551810469900, 2298776926327518674681756888156504899165530380427657240,
  27207788007684712571507029534904709939683512329965211652, 2299040022313681481749437301952181641552490706113070262, 2586122763287346432426072032328587636620621955590717465, 115128796198885489393007096788847970008088108142033698844,
  863784030136113533148480680584615029833667199709545564, 12518104079155468337476526866477
]

theorem checked11 : cliqueCoverage plan 34428371007 68719442943 partition11=true := by decide +kernel

theorem covered11 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428371007 x) (xHi : packedSubset x 68719442943)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked11 h (by decide) F loX xHi correct sorted present noClique absent

private def partition12 : Array Nat := #[
  2394559359155171908742270450679790909655803569881088013, 4501755369466939926987887049511795086828027612086665243, 392803761412476008170218886740417710863985434246593905856, 3160818821779623669033509034272372638894389930537386005,
  112735848900656320939374052263225179797273653907215548450, 2298776926327115438700675479888512137711207057291412673, 3258330211379154796062786044681253550911695902071259161, 392420640450596325788977032325439141707388953623426760751,
  2394559359155171908742284082819893210412948696424513558, 4501755369466939926987887049511795086828027612086665243, 115034630277700249725805128982913523347052407569674470592, 2681906657617040233365395048856304630765451073385463816,
  108425836703300777707046839154943986908064229769015590941, 392414674600377122661243378953992214871539658248555594815, 2204733771323021149735241967724025105832478340057989145, 670674336621182140161868858367299181468876710594215960,
  2873471523295454258919102219035568846984042458076741640, 105169109786045980398824253435313801632294384226191540255, 2586122763287346432426396476401589033424429989592564811, 105073483734004622422802572448381762340439442024505868316,
  2298776926327115459973838410583933517940350765052396618, 3258309750356232163421931193093595522949420719015657497, 394240496443416519566036484173238744943318005842325930031, 2969253956123510728960699328943736182678527875073901745,
  105264892216487857138609793096293040544099745603182985248, 392797798485682797856605995134754658836426286786082571366, 3065036388951567198997104221221531205008820384990298303, 107850979903222946593265342717360361901425114901918122017,
  2202994493499058628522092989537415503157235394995946677, 115128796198885091602842281521218044533151129632956284952, 393282691049851277682408985256904300970486899689397354530, 392318893629050703841197073493234825855475096068236050455,
  392318894999744109298876685567998240404732036542833360921, 2969253956123510728960699328943736182678527875085173942, 105264892216487857138609793096293040544099745603182985248, 7566762500799728148310578192119859252631962479607743541,
  2586122763287346432426072032120630997095844311585980422, 116469729797143146908023787330742979030999008918699311132, 392797795562747814803434980962618198519884107374210974872, 2681906657617040233365395048856307804747094321657085975,
  112640199440681972067532293479607337163015762355020496925, 1819851635076566007468670119240777101366063734811395241, 3160818821779623669033509034272372638894389930537386005, 114842958654896957460618174894177532606802338567542472738,
  2011679635543069850278595626949407137978405428401865904, 3256601254607680139069913847322005165407088920619319318, 116567093597980123938023325939355380236951538763493802031, 2681906657617040233365395048856304631090841055876812825,
  108138493789388423546104649087353303936135716183606165533, 392414674600377122661248572122420984569390459718367118498, 2204733771323021149735241967724025105832482686564892697, 2107212064484835905619716550455955370866066269803642904,
  4501755343085153252875078930734369561187379653606113303, 394715161416963339353808994085155222414215755282212062400, 2394559359155171908742270450635061318412854072226874563, 4501755369466939926987887049511795086828027612086665243,
  392414673139055282010618839799306476512838076796685255872, 392318895090552341533535682287686403456712061079299096600, 18295936950414854141354947067905520414526335621201855676, 3160818821779623669033509034272372638894389930537386005,
  108521432086844780202256649527182156553253633458711756834, 2586122763287346432426072032120652303406980185195414721, 116469729797143146908023787330742979030999008918699311132, 393180923832490110723221809546253373272263299206043599980,
  2396205100852043465104693743758102984638312226661794942, 2300514742627139203382638651996964548123312434779848731, 392318894999743706729862125545537386896804550980489183257, 116088263345368630337926334435896685058435759432560870588,
  2586122763287346432426072032120630314566032105069740223, 115128796198885489393007096788847970008088108142033698844, 395000757903010143063069915205713399933229183453670999126, 2681906657617040233365395048856307804751316446308728855,
  106318634873587257894090564985005166165826761344348454941, 2011428192701163854254477388723442850148782014831658057, 3256601254607680139069913847322005165407088920619319318, 115513612527350369506344799245725991576873438842316783663,
  392797796933216823414952309735207925184235416085942898714, 2299083932635695975444331844546091929912307169452425240, 2777689090467397448600330485047472875591617433643057177, 105073347814240453875515061764889451044165798177160495134,
  2011428166118703805465301181479348730403928722859820106, 3256601254607680139069913847322005165407088920619319318, 115513612526257632991616798711790741381513669128523743279, 392318892076696233146678980211205247290215573906896130073,
  2300505973617315217965129429887990092465114447150579736, 2777689090467397448600330485047472875591617433642729497, 105073347814240453875515061764889451044165798177160495134, 2107212060649103972903840509460056743853008005293081674,
  4501755343085153252875078930734369561187379653606113303, 394715145342117884603886105801963883842455876164328228018, 2300505973639615963168852349888060638369108054753542168, 392318893538219768313447082572115904235881757941470134297,
  22318693900138693148027987566996587200680490730308763673, 2394559363838720426879004563841558894527612972808273943, 2681906657617040233365395048856307803932229203291799579, 106318634873587257894090564985005166165826761344348454941,
  4310155427481986486329498674443609259721229424560571465, 2969253956123510728960699328943736182678527875073900553, 105264892216487825492349669449015938450261254448739319840, 392414674509524289276469364102106460076336238378955899969,
  115512222705548417014235403759192748362945090062383120409, 2396286944921433250469586963743091251197773731688022038, 392318897922769684705881052593586695599986199236723081243, 2202994493499117157888909411476643897574556635451753622,
  115128796198885091602842281521218044533151129632956284952, 107946768184443768532772335184518222751118796212472315938, 339381126238
]

theorem checked12 : cliqueCoverage plan 34428372031 68719437823 partition12=true := by decide +kernel

theorem covered12 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428372031 x) (xHi : packedSubset x 68719437823)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked12 h (by decide) F loX xHi correct sorted present noClique absent

private def partition13 : Array Nat := #[
  2298776926327115438700675559116652643856644126123294733, 3258330211379154796062786044681253550911695902071259161, 2208963357730875212312426139459474524713742059215781935, 21173588276961397271813123920286559316213061275394510856,
  2011723416278227934875920828067329724296626869622013975, 3256601254607680139069913847322005165407088920619319318, 116567162289649828276200791963134662682744809716287799343, 2394559359155171908742270450678581984171993505739247646,
  4501755369466939926987887049511795086828027612086665243, 2400525208862448139808325877499400116221550027315152064, 116667210821181460854714662072824075488321897021578153994, 116092523531856500825660540289074639906283825055925993497,
  2586122789782017698376498434891681587254075012916248600, 766499153643442461920007125062282732607191690529476608, 2969253956123510728960699328943736182678527875073900553, 109958145195150236846342383368065760018832170315484823584,
  110154112080011007526633979478283144879288801014618850369, 116092529377863051510401680787808472141163561945142853654, 2681906657617040233365395048856308357336252831246123032, 108425836703300777707046839154943986908064229769015590941,
  2011428192701175408366330062440831445094930150215124031, 3256601254607680139069913847322005165407088920619319318, 110149796289402945843647479162287494367621738690068348975, 110154112080011007526633656307970708592612194390384316428,
  2298776926327499618869209315602550950171751602712018968, 2394559359155239631117636606054833374372390216954089476, 113123319267478606687084336048195004530050536817953607684, 2969253956123510728960699328943736182678527875087140028,
  106797373142114341075978292624568247327618520875981144096, 2107212060648710600729428547775893230141290525213131841, 4501755343085153252875078930734369561187379653606113303, 2396205035109808685737111980429647030973127718512755904,
  2203307260715933822617921343012595255467264710107074572, 2586122763287729936209672502401298943742554267813740568, 2202994498293809026454492817281040969891066529080676353, 2586122763287751034178535941767470817660543061460582424,
  2396295648925970271701548185953157343400697540242116608, 104311464061515497853680530466198749240389087089062051867, 2298776926327115438700672627673430671856238756764583069, 3258309750356232163421931193093595522949420719015657497,
  2208980895616724496844773727154555415246656677883281455, 21173605814981049326036545415751606583630139713761316884, 2011723416144427547073140140472423641599267042810658839, 3256601254607680139069913847322005165407088920619319318,
  115513612529179030612624310343339174030148292260855414831, 2681906657617040233365395048856304631090840909652627480, 106893320701411966215974945120186532109683788515167305757, 115517852319048169215629335999339442745549906933235450953,
  2586122789648215949444250064980405857592278062896513047, 2394559363839716412229464415161685279702693489841803272, 112452853929851417648593001203053653508690231693355126789, 2298776926327115439749611430617678453831579158472818921,
  3258309750356232163421931193093595522949420719015657497, 107084773054969688991347435601750783343716533859622453295, 2394559359155171908742270450635060635911747352564139185, 4501755369154729494208458325530295031010950551002939419,
  2400523747360810468654195009410795522006569069089391794, 115517846473040230865533185373045807432377776244543328265, 115517843550038343188517300652386476574399057755650064409, 2586122789648214588314782379796321131114925738272817176,
  2107212065153856204709865153198330315434923303275728900, 4501755343085153252875078930734369561187379653606113303, 105743954917593720833078697546195270077523134061058589874, 2777689090467397448600330485047472875543203715978495079,
  105073356583250277860932570986998447341863916112755752990, 115517850857545142858241940459469227245374449836666586186, 2586122789648215268879516221673266227647533298665324569, 2681906657617442453099752533204016804079664741605576710,
  2586122789648214588314782379796317460212838680546578438, 2298776930765366973852033313830063016981544797039693828, 22318682141068639658919010608932191888847657239301521433, 2202994493499127371588559972539954414751256120422629400,
  115128796198885091602842281521218044533151129632956284952, 107946768184443768532772335184518222751120485062332579874, 2010707770447026521182
]

theorem checked13 : cliqueCoverage plan 34428376127 68719441919 partition13=true := by decide +kernel

theorem covered13 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428376127 x) (xHi : packedSubset x 68719441919)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked13 h (by decide) F loX xHi correct sorted present noClique absent

private def partition14 : Array Nat := #[
  2914598230075898658828
]

theorem checked14 : cliqueCoverage plan 34428374079 68719443967 partition14=true := by decide +kernel

theorem covered14 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34428374079 x) (xHi : packedSubset x 68719443967)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked14 h (by decide) F loX xHi correct sorted present noClique absent

private def partition15 : Array Nat := #[
  10062031041305507592466684772368
]

theorem checked15 : cliqueCoverage plan 34427945023 68719476735 partition15=true := by decide +kernel

theorem covered15 {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (loX : packedSubset 34427945023 x) (xHi : packedSubset x 68719476735)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) :=
  cliqueCoverage_sound plan checked15 h (by decide) F loX xHi correct sorted present noClique absent

end RamseyC11.CliqueProfiles.Ear4Length4
end

section
namespace RamseyC11.CliqueProfiles.Ear4Length4

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem covered {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9→Fin n} (F : AttachmentFrame f) {x : Nat}
    (lower : packedSubset 34427912255 x) (upper : packedSubset x 68719476735)
    (correct : ∀ i j, packedGraph x i j=true ↔ G.Adj (f i) (f j))
    (sorted : earRowsOrdered 4 5 3 x) (present : earEndsPresent (q:=4) x (0:Fin 5) 2=true)
    (noClique : ¬G.ContainsClique 5)
    (absent : NoEarAtLengths G (fun i : Fin 4 => f (i.castAdd 5)) 3 8) :
    ∃ t, packedSubset x t ∧ plan.accepted t=true ∧ (plan.exactCore=true → x=t) := by
  rcases regionSplit lower upper 15 with l0|r0
  · rcases regionSplit lower l0 16 with l1|r1
    · rcases regionSplit lower l1 17 with l2|r2
      · rcases regionSplit lower l2 18 with l3|r3
        · exact covered0 h F lower l3 correct sorted present noClique absent
        · rcases regionSplit r3 l2 10 with l5|r5
          · rcases regionSplit r3 l5 11 with l6|r6
            · exact covered1 h F r3 l6 correct sorted present noClique absent
            · exact covered2 h F r6 l5 correct sorted present noClique absent
          · exact covered3 h F r5 l2 correct sorted present noClique absent
      · rcases regionSplit r2 l1 18 with l3328|r3328
        · exact covered4 h F r2 l3328 correct sorted present noClique absent
        · rcases regionSplit r3328 l1 10 with l3330|r3330
          · rcases regionSplit r3328 l3330 11 with l3331|r3331
            · exact covered5 h F r3328 l3331 correct sorted present noClique absent
            · rcases regionSplit r3331 l3330 12 with l4879|r4879
              · exact covered6 h F r3331 l4879 correct sorted present noClique absent
              · exact covered7 h F r4879 l3330 correct sorted present noClique absent
          · exact covered8 h F r3330 l1 correct sorted present noClique absent
    · rcases regionSplit r1 l0 17 with l8451|r8451
      · exact covered9 h F r1 l8451 correct sorted present noClique absent
      · rcases regionSplit r8451 l0 18 with l8453|r8453
        · exact covered10 h F r8451 l8453 correct sorted present noClique absent
        · rcases regionSplit r8453 l0 10 with l8455|r8455
          · exact covered11 h F r8453 l8455 correct sorted present noClique absent
          · rcases regionSplit r8455 l0 11 with l10347|r10347
            · rcases regionSplit r8455 l10347 12 with l10348|r10348
              · exact covered12 h F r8455 l10348 correct sorted present noClique absent
              · exact covered13 h F r10348 l10347 correct sorted present noClique absent
            · exact covered14 h F r10347 l0 correct sorted present noClique absent
  · exact covered15 h F r0 upper correct sorted present noClique absent

end RamseyC11.CliqueProfiles.Ear4Length4
end

section
namespace RamseyC11.CliqueProfiles.Ear4Length5

open RamseyC9 K6EarCores SixEarExtension

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def group8_seed0 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609786409279, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 726193890610, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726156211795, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726154962820, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726170634085, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27164706705, 0, 35470534545,
  0, 45489665057, 0, 0, 0, 0, 0, 27167062290, 0,
  35489478930, 38999123250, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 35468703315, 38961444435, 45387118163, 0, 0, 0, 0, 0,
  27164514180, 0, 0, 38960195460, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 35486013285, 38975866725, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 36391101270, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45386708327, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2274443829, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2274435926, 2542015318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  895982257, 0, 0, 0, 0, 45442961, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 62220177, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78997393, 0,
  0, 79197779, 79263315, 0, 75982257, 45442961, 62220177, 78997393, 0,
  56321937, 0, 1219848081, 1215716241, 0, 0, 0, 0, 0,
  56321937, 0, 56014737, 76244881, 75983761, 0, 0, 0, 0,
  0, 0, 56014737, 0, 76248659, 55999377, 895990417, 55998641, 55998642,
  0, 79197779, 1219848081, 76244881, 76248659, 0, 895978385, 0, 55998897,
  55998898, 0, 79263315, 1215716241, 75983761, 55999377, 895978385, 0, 0,
  895982257, 0, 0, 0, 0, 0, 895990417, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 55999665, 0,
  895982769, 0, 0, 0, 0, 0, 734357393, 0, 55999666,
  0, 0, 0, 0, 0, 0, 0, 1002792849, 62678929,
  0, 0, 0, 0, 0, 0, 0, 0, 1271228305,
  0, 79459923, 79464337, 0, 0, 1215716289, 750086033, 1018521489, 1286956945,
  0, 901539729, 56346513, 0, 0, 0, 0, 0, 63661969,
  0, 902522769, 0, 896255889, 0, 0, 0, 55999425, 55999426,
  0, 80442963, 56407953, 896317329, 0, 76330897, 895990929, 0, 0,
  0, 0, 80447377, 0, 0, 76269457, 0, 0, 0,
  895982529, 0, 0, 0, 0, 0, 895994769
]⟩
  edges := 43
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed1 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17610054844735, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  726462326065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726407870035, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726406621060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726438020965, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27167062305, 0, 35489478945,
  39267558705, 45489665057, 0, 0, 0, 0, 0, 27163658130, 0,
  35453757330, 0, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 35452974675, 39213102675, 45403895379, 0, 0, 0, 0, 0,
  27163531140, 0, 0, 39211853700, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 35485030245, 39243253605, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 36392145750, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45403420007, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2274509109, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2274497366, 2542015318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 895982258, 0, 0, 0, 0, 62220178, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78997394, 0,
  0, 79197779, 79263315, 0, 75982257, 75982258, 62220178, 78997394, 0,
  56321938, 0, 1219848082, 1215716242, 0, 0, 0, 0, 0,
  56321938, 0, 56014738, 76244882, 75983762, 0, 0, 0, 0,
  0, 0, 56014738, 0, 76248659, 55999378, 895990418, 55998641, 55998642,
  0, 79197779, 1219848082, 76244882, 76248659, 0, 895978386, 0, 55998897,
  55998898, 0, 79263315, 1215716242, 75983762, 55999378, 895978386, 0, 0,
  0, 895982258, 0, 0, 0, 0, 895990418, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 55999665, 0,
  0, 0, 0, 0, 0, 0, 1215716530, 0, 55999666,
  0, 895982770, 0, 0, 0, 0, 0, 1002792850, 62678930,
  0, 0, 0, 0, 0, 0, 0, 0, 1271228306,
  0, 79459923, 79464338, 0, 0, 1215716289, 1215716290, 1018521490, 1286956946,
  0, 901539730, 56346514, 0, 0, 0, 0, 0, 63661970,
  0, 902522770, 0, 896255890, 0, 0, 0, 55999425, 55999426,
  0, 80442963, 56407954, 896317330, 0, 76330898, 895990930, 0, 0,
  0, 0, 80447378, 0, 0, 76269458, 0, 0, 0,
  0, 895982530, 0, 0, 0, 0, 895994770
]⟩
  edges := 43
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed2 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17610591715647, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  726745449505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 726745449490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726689679205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27172242465, 0, 0,
  39550682145, 45489665057, 0, 0, 0, 0, 0, 27172242450, 0,
  0, 39550682130, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 35468318565, 39494911845, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2215876453, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2216769910, 2542015318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 75995827, 0, 0, 0, 0, 78997395, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 78997395, 0,
  75983699, 0, 1219848083, 75995987, 0, 0, 0, 0, 0,
  75983699, 0, 76002899, 76244883, 1215936083, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 0, 76003987, 55998641, 55998642,
  0, 79197779, 1219848083, 76244883, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 0, 79263315, 75995987, 1215936083, 0, 1220114003, 0, 0,
  0, 0, 75995827, 1269397075, 0, 0, 76003987, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 55999665, 895978673,
  0, 0, 0, 0, 0, 0, 1215716530, 0, 55999666,
  895978674, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  0, 0, 75996339, 1215933619, 0, 0, 0, 0, 1271228307,
  79456147, 79459923, 1271428691, 1271494227, 0, 1215716289, 1215716290, 1215716291, 1286956947,
  0, 1215744851, 76008275, 0, 0, 0, 0, 0, 75983811,
  80439187, 1215741011, 0, 1216132691, 76330579, 0, 0, 55999425, 55999426,
  0, 80442963, 76004435, 1216071251, 0, 1221293651, 76004499, 1216072339, 895978433,
  895978434, 0, 1287157331, 0, 76269139, 1220310611, 0, 0, 0,
  0, 0, 75996099, 1287222867, 0, 0, 76008339, 0, 0,
  0, 0, 0, 1215933379, 0, 0, 0, 1216133779
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed3 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17611665457471, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727065187105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727065187090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 35592229665,
  39870419745, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  35592229650, 39870419730, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 36394111830, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45434877287, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2274631989, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2274628438, 2542015318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 75995827, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 0, 77040467, 75995987, 1215933267, 0, 0, 0, 0,
  75983699, 0, 76002899, 1232647763, 1215936083, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 77297235, 1235973715, 55998641, 55998642,
  0, 79197779, 77040467, 1232647763, 76248659, 0, 1236825683, 0, 55998897,
  55998898, 0, 79263315, 75995987, 1215936083, 77297235, 1236825683, 0, 0,
  0, 0, 75995827, 1269397075, 1215933267, 0, 1235973715, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 75984049, 55999665, 0,
  0, 0, 0, 0, 0, 0, 1215716530, 75984050, 55999666,
  0, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  0, 77040819, 75996339, 1215933619, 0, 0, 0, 0, 0,
  0, 79459923, 1271428691, 1271494227, 0, 1215716289, 1215716290, 1215716291, 0,
  0, 1215744851, 76008275, 1232653139, 1215941459, 0, 75983809, 75983810, 75983811,
  0, 1215741011, 0, 1216132691, 0, 0, 0, 55999425, 55999426,
  0, 80442963, 76004435, 1216071251, 0, 1221293651, 1238070867, 0, 0,
  0, 77040579, 1287157331, 1232649299, 0, 1220310611, 0, 0, 0,
  0, 0, 75996099, 1287222867, 1215937619, 0, 1237087827, 0, 0,
  0, 0, 0, 1215933379
]⟩
  edges := 27
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed4 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17613812941119, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727300195105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727300195090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727300194835, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27270857505, 0, 0,
  40105427745, 45489665057, 0, 0, 0, 0, 0, 27270857490, 0,
  0, 40105427730, 45489665042, 0, 0, 0, 0, 0, 27270857235,
  0, 0, 40105427475, 45456262163, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 35468302710, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45452760199, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 2215860598, 2542015318, 0, 0,
  0, 0, 0, 0, 0, 0, 2216768871, 2503087239, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [5, 6, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 1215911601, 0, 55998641, 1215715761,
  0, 0, 0, 0, 0, 75982258, 1215911602, 0, 55998642,
  1215715762, 0, 0, 0, 0, 0, 75982259, 1215911603, 0,
  0, 1215715763, 0, 0, 0, 0, 0, 0, 79067475,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 0, 0, 75995987, 1215933267, 1215911601, 1215911602, 1215911603, 79067475,
  75983699, 0, 76002899, 1219918163, 1215936083, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 76003667, 1216063827, 55998641, 55998642,
  0, 79197779, 0, 1219918163, 76248659, 0, 1220114003, 0, 1215715761,
  1215715762, 1215715763, 79263315, 75995987, 1215936083, 76003667, 1220114003, 0, 0,
  0, 0, 0, 1269397075, 1215933267, 0, 1216063827, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 55999665, 895978673,
  0, 0, 0, 0, 0, 0, 1215716530, 0, 55999666,
  895978674, 0, 0, 0, 0, 0, 0, 1215716531, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1271298387, 79459923, 1271428691, 1271494227, 0, 1215716289, 1215716290, 1215716291, 0,
  0, 1215744851, 76008275, 0, 1215941459, 0, 0, 0, 0,
  1287027027, 1215741011, 0, 1216132691, 0, 0, 0, 55999425, 55999426,
  0, 80442963, 76004435, 1216071251, 0, 1221293651, 1216072019, 0, 895978433,
  895978434, 0, 1287157331, 0, 0, 1220310611, 0, 0, 0,
  0, 0, 0, 1287222867, 1215937619, 0, 1216133459
]⟩
  edges := 27
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed5 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17884395880767, ⟨#[
  0, 0, 0, 0, 0, 434774705185, 0, 0, 662320940065,
  0, 0, 0, 0, 0, 0, 434774705170, 0, 0,
  662320940050, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 567493171045, 662265169765, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 35468323190, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2215881078, 2542015318, 2843231062, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368,
  2843104072, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2736867449
]⟩, 2, [5, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 0,
  895982257, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  0, 895982258, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 75995827, 0, 0, 0, 0, 1263958435, 79067555,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 1263958435, 0,
  75983699, 0, 0, 0, 1215933267, 0, 0, 0, 79067555,
  75983699, 0, 76002899, 1219918243, 1215936083, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 76003747, 0, 55998641, 55998642,
  0, 79197779, 0, 1219918243, 76248659, 0, 1220114003, 0, 0,
  0, 0, 79263315, 0, 1215936083, 76003747, 1220114003, 0, 75996067,
  895982257, 895982258, 75995827, 1269397075, 1215933267, 0, 0, 0, 75996067,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1215937699, 0, 0, 0, 0, 0, 0, 0, 0,
  1215941539
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed6 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518104831, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867138390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489656882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491696149, 0, 0, 0,
  0, 0, 0, 0, 0, 40672371030, 45486448982, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716821, 0, 2216769381, 2542023189, 0, 0, 0,
  0, 0, 0, 0, 0, 2268340566, 2536776022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  627546801, 0, 0, 0, 0, 75982258, 0, 0, 45643345,
  45708881, 732526161, 0, 0, 0, 0, 75982259, 0, 0,
  62420561, 62486097, 1000961617, 0, 0, 0, 0, 0, 0,
  0, 79197777, 79263313, 1269397073, 75982257, 75982258, 75982259, 0, 0,
  75983697, 0, 76240499, 75995985, 58305361, 0, 0, 0, 0,
  75983697, 0, 76002897, 58242641, 58308177, 0, 0, 0, 0,
  0, 0, 76002897, 0, 76248657, 0, 0, 39221425, 45643345,
  62420561, 79197777, 76240499, 58242641, 76248657, 0, 1220114001, 0, 39221681,
  45708881, 62486097, 79263313, 75995985, 58308177, 0, 1220114001, 0, 0,
  627546801, 732526161, 1000961617, 1269397073, 58305361, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 627543217,
  627547313, 0, 0, 0, 0, 0, 58088626, 75984050, 45905489,
  734557777, 734623313, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682705, 1002993233, 1003058769, 0, 0, 0, 0, 0, 79451763,
  0, 79459921, 1271428689, 1271494225, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116945, 76008273, 58248017, 58313553, 0, 75983809, 75983810, 75983811,
  0, 58113105, 0, 58504785, 76330577, 0, 0, 39222209, 46888529,
  63665745, 80442961, 76004433, 58443345, 0, 1221293649, 0, 0, 627542977,
  750286417, 1018721873, 1287157329, 58244177, 76269137, 1220310609, 0, 0, 0,
  627547073, 750351953, 1018787409, 1287222865, 58309713
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed7 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518105023, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45486445142, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45486514504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2216769381, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2536772182, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2536841544
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  627546801, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 895982258, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 1000961618, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 0, 76240499, 75995986, 58305362, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 0, 0, 39221425, 55998642,
  62420562, 79197778, 76240499, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  55998898, 62486098, 79263314, 75995986, 58308178, 0, 1220114002, 0, 0,
  627546801, 895982258, 1000961618, 1269397074, 58305362, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 627543217,
  627547313, 0, 0, 0, 0, 0, 58088626, 75984050, 55999666,
  895978674, 895982770, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 1003058770, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 76008274, 58248018, 58313554, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 55999426,
  63665746, 80442962, 76004434, 58443346, 0, 1221293650, 0, 0, 627542977,
  895978434, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  627547073, 895982530, 1018787410, 1287222866, 58309714
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed8 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518105279, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45486445142, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2216769381, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2536772182, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  627546801, 0, 0, 0, 0, 75982258, 0, 0, 72775858,
  72776114, 1164417714, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 1000961618, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 0, 76240499, 75995986, 58305362, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 0, 0, 39221425, 72775858,
  62420562, 79197778, 76240499, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  72776114, 62486098, 79263314, 75995986, 58308178, 0, 1220114002, 0, 0,
  627546801, 1164417714, 1000961618, 1269397074, 58305362, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 627543217,
  627547313, 0, 0, 0, 0, 0, 58088626, 75984050, 72776882,
  1164414130, 1164418226, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 1003058770, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 76008274, 58248018, 58313554, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 72776642,
  63665746, 80442962, 76004434, 58443346, 0, 1221293650, 0, 0, 627542977,
  1164413890, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  627547073, 1164417986, 1018787410, 1287222866, 58309714
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed9 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518105407, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2216769381, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 2542015318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  895982257, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 895982258, 0, 0, 0, 0, 75982259, 0, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 0, 76240499, 75995987, 1215933267, 0, 0, 0, 0,
  75983699, 0, 76002899, 72792179, 1215936083, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  72775859, 79197779, 76240499, 72792179, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 72776115, 79263315, 75995987, 1215936083, 0, 1220114003, 0, 0,
  895982257, 895982258, 1164417715, 1269397075, 1215933267, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 55999665, 895978673,
  895982769, 0, 0, 0, 0, 0, 58088626, 75984050, 55999666,
  895978674, 895982770, 0, 0, 0, 0, 0, 1215716531, 75984051,
  72776883, 1164414131, 1164418227, 0, 0, 0, 0, 0, 79451763,
  0, 79459923, 1271428691, 1271494227, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 1215744851, 76008275, 1221285491, 1215941459, 0, 75983809, 75983810, 75983811,
  0, 1215741011, 0, 1216132691, 76330579, 0, 0, 55999425, 55999426,
  72776643, 80442963, 76004435, 1216071251, 0, 1221293651, 0, 0, 895978433,
  895978434, 1164413891, 1287157331, 1220302451, 76269139, 1220310611, 0, 0, 0,
  895982529, 895982530, 1164417987, 1287222867, 1215937619
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed10 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518106751, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867139665, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867135330, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867090195, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867134565, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867138390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727781364040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672372305, 45486450257, 0, 0, 0, 0, 0, 0, 0,
  0, 40672367970, 45489656882, 0, 0, 0, 0, 0, 0,
  0, 0, 40672322835, 45489656867, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45486335252, 0, 0, 0, 0,
  0, 0, 0, 0, 40672367205, 45491696149, 0, 0, 0,
  0, 0, 0, 0, 0, 40672371030, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40586596680, 45489467720,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716821, 0, 2218222101, 2542023189, 0, 0, 0,
  0, 0, 0, 0, 0, 2268340566, 2542022950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539794760
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 75982258, 0, 0, 45643345,
  45708881, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420561, 62486097, 0, 0, 0, 0, 0, 0, 0,
  0, 79197777, 79263313, 1269397073, 75982257, 75982258, 75982259, 0, 0,
  75983697, 76002658, 40340305, 40344401, 0, 0, 0, 0, 0,
  75983697, 0, 76002897, 58242641, 58308177, 0, 0, 0, 0,
  0, 76002658, 76002897, 0, 76248657, 0, 0, 0, 45643345,
  62420561, 79197777, 40340305, 58242641, 76248657, 0, 1220114001, 0, 0,
  45708881, 62486097, 79263313, 40344401, 58308177, 0, 1220114001, 0, 0,
  0, 0, 0, 1269397073, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 0, 40340657,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 45905489,
  734557777, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682705, 1002993233, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459921, 1271428689, 1271494225, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116945, 40356689, 58248017, 0, 0, 75983809, 75983810, 75983811,
  0, 58113105, 0, 58504785, 76330577, 0, 0, 0, 46888529,
  63665745, 80442961, 40352849, 58443345, 0, 1221293649, 0, 0, 40340417,
  750286417, 1018721873, 1287157329, 58244177, 76269137, 1220310609, 0, 0, 0,
  0, 0, 0, 1287222865
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed11 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518106815, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867134565, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 40672367205, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2215867941, 0, 2842902821, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 0, 2842902822, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842894664
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  40344241, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 75995826, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 1000961618, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002658, 58242402, 75995986, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 76002658, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 58242402, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  0, 62486098, 79263314, 75995986, 58308178, 0, 1220114002, 0, 0,
  40344241, 75995826, 1000961618, 1269397074, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 40340657,
  40344753, 0, 0, 0, 0, 0, 58088626, 75984050, 0,
  0, 75996338, 58305714, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 1003058770, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 76008274, 58248018, 0, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 0,
  63665746, 80442962, 76004434, 58443346, 0, 1221293650, 0, 0, 40340417,
  0, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  40344513, 75996098, 1018787410, 1287222866, 0, 0, 0, 0, 0,
  0, 0, 58305474
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed12 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518106943, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867151905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867012450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867008595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867134565, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672384545, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  0, 40672245090, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 40672241235, 45491693139, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672367205, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489467720,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 0,
  0, 2271556626, 0, 2843230994, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271363381, 0, 2843091253, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842894664
]⟩, 3, [1, 4, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 79337314, 75982257, 75982258, 75982259, 0, 0,
  75983699, 76002658, 58242402, 58307938, 0, 0, 0, 0, 0,
  75983699, 0, 76002899, 0, 75996002, 0, 0, 0, 0,
  0, 76002658, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  0, 79197779, 58242402, 0, 76248659, 0, 76257122, 0, 55998897,
  55998898, 0, 79263315, 58307938, 75996002, 0, 76257122, 0, 0,
  0, 0, 0, 79337314, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 55999665, 40340657,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 55999666,
  895978674, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  0, 62687074, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459923, 79464290, 79468386, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 1215744851, 58504546, 76330338, 0, 0, 75983809, 75983810, 75983811,
  0, 1215741011, 0, 76008290, 58248034, 0, 0, 55999425, 55999426,
  0, 80442963, 58443106, 76004450, 0, 76330850, 0, 0, 40340417,
  895978434, 63670114, 80447330, 76268898, 58244194, 76269410, 0, 0, 0,
  0, 0, 0, 80451426
]⟩
  edges := 15
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed13 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518108863, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867155745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867012690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867008355, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727785480520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672388385, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  0, 40672245330, 45491697234, 0, 0, 0, 0, 0, 0,
  0, 0, 40672240995, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45486592532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672301925, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40590713160, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2271428901, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2542018870, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539856200
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002659, 57117522, 57121618, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 76002659, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 57117522, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  0, 62486098, 79263314, 57121618, 58308178, 0, 1220114002, 0, 0,
  0, 0, 0, 1269397074, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 57117873,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 0,
  57117874, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 57133906, 58248018, 0, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 0,
  63665746, 80442962, 57130066, 58443346, 0, 1221293650, 0, 0, 57117633,
  57117634, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  0, 0, 0, 1287222866
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed14 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518112959, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867347505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867347475, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672580145, 45486466337, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45486261842, 0, 0, 0, 0, 0, 0,
  0, 0, 40672580115, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45489598757, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45486445142, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2271490341, 2539925797, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2536772182, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 73898674, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 0, 73894738, 73898834, 58305362, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 73894738, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  0, 62486098, 79263314, 73898834, 58308178, 0, 1220114002, 0, 0,
  0, 73898674, 0, 1269397074, 58305362, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 73895089,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 0,
  73895090, 73899186, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 73911122, 58248018, 58313554, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 0,
  63665746, 80442962, 73907282, 58443346, 0, 1221293650, 0, 0, 73894849,
  73894850, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  0, 73898946, 0, 1287222866, 58309714
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed15 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518239935, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867155745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867012690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867008355, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672388385, 45487449377, 0, 0, 0, 0, 0, 0, 0,
  0, 40672245330, 45487306322, 0, 0, 0, 0, 0, 0,
  0, 0, 40672240995, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 40672301925, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2222338341, 0, 2842964261, 0, 0,
  0, 0, 0, 0, 0, 2269319766, 0, 2842960182, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843095368
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002659, 57117522, 57121618, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 75019858, 75085394, 0, 0, 0, 0,
  0, 76002659, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 57117522, 75019858, 76248658, 0, 1220114002, 0, 39221681,
  0, 62486098, 79263314, 57121618, 75085394, 0, 1220114002, 0, 0,
  0, 0, 0, 1269397074, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74865841, 75984049, 39222449, 57117873,
  0, 0, 0, 0, 0, 0, 74865842, 75984050, 0,
  57117874, 0, 0, 0, 0, 0, 0, 74865843, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 0,
  0, 79459922, 1271428690, 1271494226, 0, 74865601, 74865602, 74865603, 0,
  0, 74894162, 57133906, 75025234, 0, 0, 75983809, 75983810, 75983811,
  0, 74890322, 0, 75282002, 76330578, 0, 0, 39222209, 0,
  63665746, 80442962, 57130066, 75220562, 0, 1221293650, 0, 0, 57117633,
  57117634, 1018721874, 1287157330, 75021394, 76269138, 1220310610, 0, 0, 0,
  0, 0, 0, 1287222866
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed16 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518244159, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867347745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867347730, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672580385, 45487641377, 0, 0, 0, 0, 0, 0, 0,
  0, 40672580370, 45487641362, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45489594677, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45487362902, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2271486261, 0, 2842960181, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2842956630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843104072
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 73898675, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 0, 73894739, 73898835, 75082579, 0, 0, 0, 0,
  75983699, 0, 76002899, 75019859, 75085395, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  0, 79197779, 73894739, 75019859, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 0, 79263315, 73898835, 75085395, 0, 1220114003, 0, 0,
  0, 0, 73898675, 1269397075, 75082579, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74865841, 75984049, 55999665, 73895089,
  0, 0, 0, 0, 0, 0, 74865842, 75984050, 55999666,
  73895090, 0, 0, 0, 0, 0, 0, 74865843, 75984051,
  0, 73895091, 73899187, 75082931, 0, 0, 0, 0, 0,
  0, 79459923, 1271428691, 1271494227, 0, 74865601, 74865602, 74865603, 0,
  0, 74894163, 73911123, 75025235, 75090771, 0, 75983809, 75983810, 75983811,
  0, 74890323, 0, 75282003, 76330579, 0, 0, 55999425, 55999426,
  0, 80442963, 73907283, 75220563, 0, 1221293651, 0, 0, 73894849,
  73894850, 73894851, 1287157331, 75021395, 76269139, 1220310611, 0, 0, 0,
  0, 0, 73898947, 1287222867, 75086931, 0, 0, 0, 0,
  0, 0, 0, 75082691
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed17 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518502079, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867155745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867012690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867008355, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727818903880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672388385, 45488682017, 0, 0, 0, 0, 0, 0, 0,
  0, 40672245330, 45488682002, 0, 0, 0, 0, 0, 0,
  0, 0, 40672240995, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45488681492, 0, 0, 0, 0,
  0, 0, 0, 0, 40672301925, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40624136520, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2271428901, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2270314806
]⟩, 3, [4, 5, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 75978417, 0, 56981681, 56981937,
  0, 0, 0, 0, 0, 75982258, 75978418, 0, 56981682,
  56981938, 0, 0, 0, 0, 0, 75982259, 75978419, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002659, 57117522, 57121618, 0, 75978417, 75978418, 75978419, 0,
  75983698, 0, 76002898, 76244818, 1215936082, 0, 0, 0, 0,
  0, 76002659, 76002898, 0, 76248658, 0, 0, 56981681, 56981682,
  62420562, 79197778, 57117522, 76244818, 76248658, 0, 1220114002, 0, 56981937,
  56981938, 62486098, 79263314, 57121618, 1215936082, 0, 1220114002, 0, 0,
  0, 0, 0, 1269397074, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 1215655089, 56982705, 39292081,
  0, 0, 0, 0, 0, 0, 1215716530, 1215655090, 56982706,
  911707314, 0, 0, 0, 0, 0, 0, 1215716531, 62678866,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79452003,
  79456082, 79459922, 1271428690, 1271494226, 0, 1215716289, 1215716290, 1215716291, 80435043,
  0, 1215744850, 57133906, 913886034, 0, 0, 1215654849, 1215654850, 63661906,
  80439122, 1215741010, 0, 1216132690, 76330578, 0, 0, 56982465, 56982466,
  63665746, 80442962, 57130066, 1216071250, 0, 1221293650, 0, 0, 39291841,
  911707074, 1018721874, 1287157330, 913882194, 76269138, 1220310610, 0, 0, 0,
  0, 0, 0, 1287222866
]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed18 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518502207, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672301925, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45488480584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 2017596261, 2216769141, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 2216768886, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216769111
]⟩, 3, [4, 5, 6, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 75978417, 0, 56981681, 56981937,
  56072881, 0, 0, 0, 0, 75982258, 75978418, 0, 56981682,
  56981938, 56072882, 0, 0, 0, 0, 75982259, 75978419, 0,
  0, 0, 75995827, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 76002659, 76240739, 75995987, 0, 75978417, 75978418, 75978419, 0,
  75983699, 0, 76002899, 76244819, 1215936083, 0, 0, 0, 0,
  0, 76002659, 76002899, 0, 76248659, 0, 0, 56981681, 56981682,
  0, 79197779, 76240739, 76244819, 76248659, 0, 1220114003, 0, 56981937,
  56981938, 0, 79263315, 75995987, 1215936083, 0, 1220114003, 0, 0,
  56072881, 56072882, 75995827, 1269397075, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 1215655089, 56982705, 56069297,
  56073393, 0, 0, 0, 0, 0, 1215716530, 1215655090, 56982706,
  56069298, 56073394, 0, 0, 0, 0, 0, 1215716531, 1215655091,
  0, 0, 75996339, 1215933619, 0, 0, 0, 0, 79452003,
  79456083, 79459923, 1271428691, 1271494227, 0, 1215716289, 1215716290, 1215716291, 80435043,
  0, 1215744851, 76008275, 76330339, 0, 0, 1215654849, 1215654850, 1215654851,
  80439123, 1215741011, 0, 1216132691, 76330579, 0, 0, 56982465, 56982466,
  0, 80442963, 76004435, 1216071251, 0, 1221293651, 0, 0, 56069057,
  56069058, 0, 1287157331, 76268899, 76269139, 1220310611, 0, 0, 0,
  56073153, 56073154, 75996099, 1287222867, 0, 0, 0, 0, 0,
  0, 0, 0, 1215933379
]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed19 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518506303, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867347745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867347730, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450721811,
  1702380051, 0, 2270577171, 2539012627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2271486261, 2539921717, 0, 0, 0,
  0, 0, 0, 0, 0, 2270372166, 2538807622, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2538807624
]⟩, 2, [2, 4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 75978417, 0, 73758897, 73759153,
  0, 0, 0, 0, 0, 75982258, 75978418, 0, 73758898,
  73759154, 0, 0, 0, 0, 0, 75982259, 75978419, 0,
  73758899, 73759155, 1180146355, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 0, 73894739, 73898835, 1182378835, 75978417, 75978418, 75978419, 0,
  75983699, 0, 76002899, 76244819, 1215936083, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 0, 0, 73758897, 73758898,
  73758899, 79197779, 73894739, 76244819, 76248659, 0, 1220114003, 0, 73759153,
  73759154, 73759155, 79263315, 73898835, 1215936083, 0, 1220114003, 0, 0,
  0, 0, 1180146355, 1269397075, 1182378835, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1215716531, 1215655091,
  0, 1180142771, 1180146867, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1215716291, 0,
  0, 1215744851, 0, 1182321491, 1182387027, 0, 0, 0, 1215654851,
  0, 1215741011, 0, 0, 76330579, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1180142531, 0, 1182317651, 76269139, 0, 0, 0, 0,
  0, 0, 1180146627, 0, 1182383187
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed20 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518629055, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450721811,
  1702380051, 0, 2271552531, 2539987987, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2216769381, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2536772182, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 2, [2, 4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 75978417, 0, 39221425, 39221681,
  39295665, 0, 0, 0, 0, 75982258, 75978418, 0, 0,
  0, 75995826, 0, 0, 0, 0, 75982259, 75978419, 0,
  62420562, 62486098, 1000961618, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 0, 76240499, 75995986, 58305362, 75978417, 75978418, 75978419, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 76240499, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  0, 62486098, 79263314, 75995986, 58308178, 0, 1220114002, 0, 0,
  39295665, 75995826, 1000961618, 1269397074, 58305362, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1215716531, 62678866,
  0, 1002993234, 1003058770, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1215716291, 0,
  0, 58116946, 0, 58248018, 58313554, 0, 0, 0, 63661906,
  0, 58113106, 0, 0, 76330578, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1018721874, 0, 58244178, 76269138, 0, 0, 0, 0,
  0, 0, 1018787410, 0, 58309714
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed21 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518629183, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1450722066, 1702380306,
  0, 2271556626, 2539992082, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2216769381, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2216769366, 2542015318, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2538807624
]⟩, 2, [1, 4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 75978417, 0, 55998641, 55998897,
  56072881, 0, 0, 0, 0, 75982258, 75978418, 0, 55998642,
  55998898, 56072882, 0, 0, 0, 0, 75982259, 75978419, 0,
  0, 0, 75995827, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 0, 76240499, 75995987, 1215933267, 75978417, 75978418, 75978419, 0,
  75983699, 0, 76002899, 76244819, 1215936083, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  0, 79197779, 76240499, 76244819, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 0, 79263315, 75995987, 1215936083, 0, 1220114003, 0, 0,
  56072881, 56072882, 75995827, 1269397075, 1215933267, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 58088626, 58027186, 0,
  56069298, 56073394, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 58088386, 0, 0,
  0, 1215744851, 0, 76330355, 1215941459, 0, 0, 58026946, 0,
  0, 1215741011, 0, 0, 76330579, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  56069058, 0, 0, 76268915, 76269139, 0, 0, 0, 0,
  0, 56073154, 0, 0, 1215937619
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed22 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526364287, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867139665, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834511410, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867090195, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727866041620, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727831577365, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867138390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834509880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672372305, 45489473585, 0, 0, 0, 0, 0, 0, 0,
  0, 40639744050, 45489656882, 0, 0, 0, 0, 0, 0,
  0, 0, 40672322835, 45489656867, 0, 0, 0, 0, 0,
  0, 0, 0, 40671274260, 45489656612, 0, 0, 0, 0,
  0, 0, 0, 0, 40636810005, 45491696149, 0, 0, 0,
  0, 0, 0, 0, 0, 40672371030, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639742520, 45489471800,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 2271548196, 0, 2843226644, 0, 0, 0,
  0, 0, 0, 0, 2271363861, 0, 2843226645, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843091256
]⟩, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 59205042, 0, 0, 45643345,
  45708881, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420561, 62486097, 0, 0, 0, 0, 0, 78997379, 0,
  0, 79197777, 79263313, 0, 59205041, 59205042, 75982259, 78997379, 0,
  59206481, 59225442, 40340305, 40344401, 0, 0, 0, 0, 0,
  59206481, 0, 59225681, 0, 947500625, 0, 0, 0, 0,
  0, 59225442, 59225681, 0, 59471441, 0, 0, 0, 45643345,
  62420561, 79197777, 40340305, 0, 59471441, 0, 951678545, 0, 0,
  45708881, 62486097, 79263313, 40344401, 947500625, 0, 951678545, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947281073, 59206833, 0, 40340657,
  0, 0, 0, 0, 0, 0, 947281074, 59206834, 45905489,
  734557777, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682705, 1002993233, 0, 0, 0, 0, 0, 0, 1271228291,
  79456131, 79459921, 1271428689, 0, 0, 947280833, 947280834, 1215716291, 1286956931,
  0, 947309393, 40356689, 645450577, 0, 0, 59206593, 59206594, 75983811,
  80439171, 947305553, 0, 947697233, 59553361, 0, 0, 0, 46888529,
  63665745, 80442961, 40352849, 947635793, 0, 952858193, 0, 0, 40340417,
  750286417, 1018721873, 1287157329, 645446737, 59491921, 951875153
]⟩
  edges := 15
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed23 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526364735, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834723105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834723090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867286035, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727865960020, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727831361605, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40639955745, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 40639955730, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 40672518675, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 40671192660, 45491627604, 0, 0, 0, 0,
  0, 0, 0, 0, 40636594245, 45491626309, 0, 0, 0,
  0, 0, 0, 0, 0, 40671253590, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489471800,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1450721811,
  0, 0, 2271560211, 0, 2843230739, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271359301, 0, 2843091269, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843091256
]⟩, 3, [2, 4, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 72775857, 72776113,
  0, 0, 0, 0, 0, 59205042, 0, 0, 72775858,
  72776114, 0, 0, 0, 0, 0, 75982259, 0, 0,
  72775859, 72776115, 0, 0, 0, 0, 0, 78997379, 0,
  0, 0, 0, 0, 59205041, 59205042, 75982259, 78997379, 0,
  73099139, 59225442, 73107298, 947500386, 0, 0, 0, 0, 0,
  73099139, 0, 72791939, 0, 59218786, 0, 0, 0, 0,
  0, 59225442, 72791939, 0, 72776579, 0, 0, 72775857, 72775858,
  72775859, 0, 73107298, 0, 72776579, 0, 59479906, 0, 72776113,
  72776114, 72776115, 0, 947500386, 59218786, 0, 59479906, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947281073, 59206833, 72776881, 40340657,
  0, 0, 0, 0, 0, 0, 947281074, 59206834, 72776882,
  1164414130, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  72776883, 62687074, 0, 0, 0, 0, 0, 0, 1271228291,
  79456131, 0, 79464290, 0, 0, 947280833, 947280834, 1215716291, 1286956931,
  0, 1169975171, 947696994, 59553122, 0, 0, 59206593, 59206594, 75983811,
  80439171, 1170958211, 0, 59231074, 72793219, 0, 0, 72776641, 72776642,
  72776643, 0, 947635554, 59227234, 0, 59553634, 0, 0, 40340417,
  1164413890, 63670114, 80447330, 59491682, 72797059, 59492194
]⟩
  edges := 15
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed24 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526370495, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727866172705, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727865968210, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867347475, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727865959780, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727833915685, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834575160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40671405345, 45489619745, 0, 0, 0, 0, 0, 0, 0,
  0, 40671200850, 45489619730, 0, 0, 0, 0, 0, 0,
  0, 0, 40672580115, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 40671192420, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 40639148325, 45489598757, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491626310, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639807800, 45489594680,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 2271552276, 0, 2843226644, 0, 0, 0,
  0, 0, 0, 0, 2271490341, 0, 2843226405, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843099448
]⟩, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 59205042, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 78997379, 0,
  0, 79197778, 79263314, 0, 59205041, 59205042, 75982259, 78997379, 0,
  59206482, 73774979, 73894738, 73898834, 0, 0, 0, 0, 0,
  59206482, 0, 59225682, 0, 947500626, 0, 0, 0, 0,
  0, 73774979, 59225682, 0, 59471442, 0, 0, 39221425, 0,
  62420562, 79197778, 73894738, 0, 59471442, 0, 951678546, 0, 39221681,
  0, 62486098, 79263314, 73898834, 947500626, 0, 951678546, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947281073, 59206833, 39222449, 73895089,
  0, 0, 0, 0, 0, 0, 947281074, 59206834, 0,
  73895090, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 1271228291,
  79456131, 79459922, 1271428690, 0, 0, 947280833, 947280834, 1215716291, 1286956931,
  0, 947309394, 73911122, 1182321490, 0, 0, 59206593, 59206594, 75983811,
  80439171, 947305554, 0, 947697234, 59553362, 0, 0, 39222209, 0,
  63665746, 80442962, 73907282, 947635794, 0, 952858194, 0, 0, 73894849,
  73894850, 1018721874, 1287157330, 1182317650, 59491922, 951875154
]⟩
  edges := 15
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed25 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526370623, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867347745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867347730, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727866020965, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672580385, 45489619745, 0, 0, 0, 0, 0, 0, 0,
  0, 40672580370, 45489619730, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40671253605, 45489594677, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491626310, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489594680,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1450717716, 0, 0, 2271556116, 0, 2843226644, 0, 0, 0,
  0, 0, 0, 0, 2271486261, 0, 2843099445, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843099448
]⟩, 3, [3, 4, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 59205042, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 73898675, 0, 0, 0, 0, 78997379, 0,
  0, 79197779, 79263315, 1269397075, 59205041, 59205042, 75982259, 78997379, 0,
  75983699, 73774979, 73894739, 73898835, 0, 0, 0, 0, 0,
  75983699, 0, 76002899, 0, 1215936083, 0, 0, 0, 0,
  0, 73774979, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  0, 79197779, 73894739, 0, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 0, 79263315, 73898835, 1215936083, 0, 1220114003, 0, 0,
  0, 0, 73898675, 1269397075, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 947281073, 59206833, 55999665, 73895089,
  0, 0, 0, 0, 0, 0, 947281074, 59206834, 55999666,
  73895090, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  0, 73895091, 73899187, 1182379187, 0, 0, 0, 0, 1271228291,
  79456131, 79459923, 1271428691, 1271494227, 0, 947280833, 947280834, 1215716291, 1286956931,
  0, 1215744851, 73911123, 1182321491, 0, 0, 59206593, 59206594, 75983811,
  80439171, 1215741011, 0, 1216132691, 76330579, 0, 0, 55999425, 55999426,
  0, 80442963, 73907283, 1216071251, 0, 1221293651, 0, 0, 73894849,
  73894850, 73894851, 1287157331, 1182317651, 76269139, 1220310611, 0, 0, 0,
  0, 0, 73898947, 1287222867, 0, 0, 0, 0, 0,
  0, 0, 0, 1182378947
]⟩
  edges := 15
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed26 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526427775, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834511410, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727834502275, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727834502020, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867138390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834509880, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 40639744050, 45489656882, 0, 0, 0, 0, 0, 0,
  0, 0, 40639734915, 45489656867, 0, 0, 0, 0, 0,
  0, 0, 0, 40639734660, 45489656612, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491696149, 0, 0, 0,
  0, 0, 0, 0, 0, 40672371030, 45491626326, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639742520, 45489656376,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716821, 0, 2217813861, 0, 2843226645, 0, 0,
  0, 0, 0, 0, 0, 2267296086, 0, 2842833238, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842837304
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 0, 0,
  59218609, 0, 0, 0, 0, 59205042, 0, 0, 45643345,
  45708881, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420561, 62486097, 0, 0, 0, 0, 0, 78997379, 0,
  0, 79197777, 79263313, 0, 59205041, 59205042, 75982259, 78997379, 0,
  59206481, 0, 59463282, 59218769, 41528145, 0, 0, 0, 0,
  59206481, 0, 59225681, 41465425, 41530961, 0, 0, 0, 0,
  0, 0, 59225681, 0, 59471441, 0, 0, 0, 45643345,
  62420561, 79197777, 59463282, 41465425, 59471441, 0, 951678545, 0, 0,
  45708881, 62486097, 79263313, 59218769, 41530961, 0, 951678545, 0, 0,
  59218609, 0, 0, 0, 41528145, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41311409, 59206833, 0, 0,
  59219121, 41528497, 0, 0, 0, 0, 947281074, 59206834, 45905489,
  734557777, 0, 0, 0, 0, 0, 0, 62674546, 75984051,
  62682705, 1002993233, 0, 0, 0, 0, 0, 0, 79451762,
  79456131, 79459921, 1271428689, 0, 0, 41311169, 947280834, 63657586, 80434802,
  0, 41339729, 59231057, 41470801, 41536337, 0, 59206593, 59206594, 75983811,
  80439171, 41335889, 0, 41727569, 59553361, 0, 0, 0, 46888529,
  63665745, 80442961, 59227217, 41666129, 0, 952858193, 0, 0, 0,
  750286417, 1018721873, 1287157329, 41466961, 59491921, 951875153, 0, 0, 0,
  59218881, 0, 0, 0, 41532497, 0, 0, 0, 0,
  0, 41528257
]⟩
  edges := 21
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed27 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526428223, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834723105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834723090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40639955745, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 40639955730, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491626309, 0, 0, 0,
  0, 0, 0, 0, 0, 40671253590, 45485331542, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668408,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981, 0, 2217813861, 0, 2842833221, 0, 0,
  0, 0, 0, 0, 0, 2267223126, 0, 2842825814, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842837304
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 72775857, 72776113,
  0, 0, 0, 0, 0, 59205042, 0, 0, 72775858,
  72776114, 0, 0, 0, 0, 0, 75982259, 0, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 78997379, 0,
  0, 0, 0, 79337347, 59205041, 59205042, 75982259, 78997379, 0,
  73099139, 0, 59463282, 73111427, 73116018, 0, 0, 0, 0,
  73099139, 0, 72791939, 72792178, 72792434, 0, 0, 0, 0,
  0, 0, 72791939, 0, 72776579, 0, 0, 72775857, 72775858,
  72775859, 0, 59463282, 72792178, 72776579, 0, 1164417923, 0, 72776113,
  72776114, 72776115, 0, 73111427, 72792434, 0, 1164417923, 0, 0,
  0, 0, 1164417715, 79337347, 73116018, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41311409, 59206833, 72776881, 1164414129,
  0, 0, 0, 0, 0, 0, 947281074, 59206834, 72776882,
  1164414130, 0, 0, 0, 0, 0, 0, 62674546, 75984051,
  72776883, 1164414131, 1164418227, 0, 0, 0, 0, 0, 79451762,
  79456131, 0, 0, 79468419, 79473010, 41311169, 947280834, 63657586, 80434802,
  0, 73123442, 73123715, 952850034, 73124210, 0, 59206593, 59206594, 75983811,
  80439171, 73184882, 0, 72793202, 59553394, 0, 0, 72776641, 72776642,
  72776643, 0, 73185155, 72797042, 0, 1164426371, 0, 0, 1164413889,
  1164413890, 1164413891, 0, 951866994, 59491954, 1164430211, 0, 0, 0,
  0, 0, 1164417987, 80451459, 73185650, 0, 0, 0, 0,
  0, 0, 0, 0, 80456050
]⟩
  edges := 21
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed28 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526624447, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834576945, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727834563715, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727834563460, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834575160, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40639809585, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 40639796355, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 40639796100, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45487428182, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639807800, 45489660216,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2199996261, 0, 2842964261, 0, 0,
  0, 0, 0, 0, 0, 2269319766, 0, 2842956374, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842960184
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 59205042, 0, 0, 0,
  0, 59218610, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 78997379, 0,
  0, 79197778, 79263314, 0, 59205041, 59205042, 75982259, 78997379, 0,
  59206482, 0, 74865539, 59218770, 75082578, 0, 0, 0, 0,
  59206482, 0, 59225682, 75019858, 75085394, 0, 0, 0, 0,
  0, 0, 59225682, 0, 59471442, 0, 0, 39221425, 0,
  62420562, 79197778, 74865539, 75019858, 59471442, 0, 951678546, 0, 39221681,
  0, 62486098, 79263314, 59218770, 75085394, 0, 951678546, 0, 0,
  0, 59218610, 0, 0, 75082578, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74865841, 59206833, 39222449, 627543217,
  0, 0, 0, 0, 0, 0, 74865842, 59206834, 0,
  0, 59219122, 75082930, 0, 0, 0, 0, 74865843, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 1271228291,
  79456131, 79459922, 1271428690, 0, 0, 74865601, 74865602, 74865603, 1286956931,
  0, 74894162, 59231058, 75025234, 75090770, 0, 59206593, 59206594, 75983811,
  80439171, 74890322, 0, 75282002, 59553362, 0, 0, 39222209, 0,
  63665746, 80442962, 59227218, 75220562, 0, 952858194, 0, 0, 627542977,
  0, 1018721874, 1287157330, 75021394, 59491922, 951875154, 0, 0, 0,
  0, 59218882, 0, 0, 75086930, 0, 0, 0, 0,
  0, 0, 75082690
]⟩
  edges := 21
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed29 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609526624575, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834657825, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834657810, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40639890465, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  0, 40639890450, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45487362902, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2199996261, 0, 2842960181, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2842956630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842960184
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 59205042, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 75995827, 0, 0, 0, 0, 78997379, 0,
  0, 79197779, 79263315, 1269397075, 59205041, 59205042, 75982259, 78997379, 0,
  75983699, 0, 74865539, 75995987, 75082579, 0, 0, 0, 0,
  75983699, 0, 76002899, 75019859, 75085395, 0, 0, 0, 0,
  0, 0, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  0, 79197779, 74865539, 75019859, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 0, 79263315, 75995987, 75085395, 0, 1220114003, 0, 0,
  0, 0, 75995827, 1269397075, 75082579, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74865841, 59206833, 55999665, 895978673,
  0, 0, 0, 0, 0, 0, 74865842, 59206834, 55999666,
  895978674, 0, 0, 0, 0, 0, 0, 74865843, 75984051,
  0, 0, 75996339, 75082931, 0, 0, 0, 0, 1271228291,
  79456131, 79459923, 1271428691, 1271494227, 0, 74865601, 74865602, 74865603, 1286956931,
  0, 74894163, 76008275, 75025235, 75090771, 0, 59206593, 59206594, 75983811,
  80439171, 74890323, 0, 75282003, 76330579, 0, 0, 55999425, 55999426,
  0, 80442963, 76004435, 75220563, 0, 1221293651, 0, 0, 895978433,
  895978434, 0, 1287157331, 75021395, 76269139, 1220310611, 0, 0, 0,
  0, 0, 75996099, 1287222867, 75086931, 0, 0, 0, 0,
  0, 0, 0, 75082691
]⟩
  edges := 21
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed30 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609551532223, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834968865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834968850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727834968595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727868387860, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727868129590, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40640201505, 45491774241, 0, 0, 0, 0, 0, 0, 0,
  0, 40640201490, 45491774226, 0, 0, 0, 0, 0, 0,
  0, 0, 40640201235, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 40673620500, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 40672301925, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40673362230, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2271428901, 0, 2843095333, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843095368
]⟩, 3, [4, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 39351985, 75851697, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 75851698, 0,
  1213626802, 0, 0, 0, 0, 0, 75982259, 62290002, 75851699,
  62420562, 62486098, 0, 0, 0, 0, 0, 79005539, 79067218,
  79136099, 79197778, 79263314, 0, 75982257, 75982258, 75982259, 79005539, 0,
  75983698, 76002659, 57117522, 57121618, 0, 39351985, 0, 62290002, 79067218,
  75983698, 0, 76002898, 0, 1215936082, 0, 75851697, 75851698, 75851699,
  79136099, 76002659, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 57117522, 0, 76248658, 0, 1220114002, 0, 39221681,
  1213626802, 62486098, 79263314, 57121618, 1215936082, 0, 1220114002, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 75852977, 39222449, 56986801,
  0, 0, 0, 0, 0, 0, 1215716530, 75852978, 1213627570,
  56986802, 0, 0, 0, 0, 0, 0, 1215716531, 1002862674,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 1271236451,
  1271298130, 79459922, 1271428690, 0, 0, 1215716289, 1215716290, 1215716291, 1286965091,
  0, 1215744850, 57133906, 913886034, 0, 0, 75852737, 75852738, 1018591314,
  1287026770, 1215741010, 0, 1216132690, 76330578, 0, 0, 39222209, 1213627330,
  63665746, 80442962, 57130066, 1216071250, 0, 1221293650, 0, 0, 56986561,
  56986562, 1018721874, 1287157330, 913882194, 76269138, 1220310610
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed31 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609551532351, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834968865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834968850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727834968595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727868387860, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40640201505, 45491774241, 0, 0, 0, 0, 0, 0, 0,
  0, 40640201490, 45491774226, 0, 0, 0, 0, 0, 0,
  0, 0, 40640201235, 45489685523, 0, 0, 0, 0, 0,
  0, 0, 0, 40673620500, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672301925, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 0, 0, 2843230517, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2843230518
]⟩, 3, [4, 5, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 56129201, 75851697, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 56129202, 75851698, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 75851699,
  0, 1213626803, 0, 0, 0, 0, 0, 79005539, 79067219,
  79136099, 79197779, 79263315, 0, 75982257, 75982258, 75982259, 79005539, 0,
  75983699, 76002659, 0, 75995987, 0, 56129201, 56129202, 0, 79067219,
  75983699, 0, 76002899, 0, 1215936083, 0, 75851697, 75851698, 75851699,
  79136099, 76002659, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  0, 79197779, 0, 0, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 1213626803, 79263315, 75995987, 1215936083, 0, 1220114003, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 75852977, 55999665, 56986801,
  0, 0, 0, 0, 0, 0, 1215716530, 75852978, 55999666,
  56986802, 0, 0, 0, 0, 0, 0, 1215716531, 75852979,
  1213627571, 0, 0, 0, 0, 0, 0, 0, 1271236451,
  1271298131, 79459923, 1271428691, 0, 0, 1215716289, 1215716290, 1215716291, 1286965091,
  0, 1215744851, 76008275, 76330339, 0, 0, 75852737, 75852738, 75852739,
  1287026771, 1215741011, 0, 1216132691, 76330579, 0, 0, 55999425, 55999426,
  1213627331, 80442963, 76004435, 1216071251, 0, 1221293651, 0, 0, 56986561,
  56986562, 0, 1287157331, 76268899, 76269139, 1220310611
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed32 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609551659199, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834968865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834968850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727834968595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40640201505, 45489685537, 0, 0, 0, 0, 0, 0, 0,
  0, 40640201490, 45489685522, 0, 0, 0, 0, 0, 0,
  0, 0, 40640201235, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45486445142, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2216769381, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726
]⟩, 3, [4, 5, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 58218161, 75851697, 58087601, 39221681,
  0, 0, 0, 0, 0, 75982258, 58218162, 75851698, 58087602,
  1213626802, 0, 0, 0, 0, 0, 75982259, 62290002, 75851699,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 79067218,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 0, 76240499, 75995986, 58305362, 58218161, 58218162, 62290002, 79067218,
  75983698, 0, 76002898, 58242642, 58308178, 0, 75851697, 75851698, 75851699,
  0, 0, 76002898, 0, 76248658, 0, 0, 58087601, 58087602,
  62420562, 79197778, 76240499, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  1213626802, 62486098, 79263314, 75995986, 58308178, 0, 1220114002, 0, 0,
  0, 0, 0, 1269397074, 58305362, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75852977, 39222449, 929402033,
  0, 0, 0, 0, 0, 0, 58088626, 75852978, 1213627570,
  929402034, 0, 0, 0, 0, 0, 0, 1215716531, 1002862674,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79451763,
  1271298130, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 76008274, 58248018, 58313554, 0, 75852737, 75852738, 1018591314,
  1287026770, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 1213627330,
  63665746, 80442962, 76004434, 58443346, 0, 1221293650, 0, 0, 929401793,
  929401794, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  0, 0, 0, 1287222866, 58309714
]⟩
  edges := 37
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed33 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609551659071, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834968865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834968850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727834968595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727781034070, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40640201505, 45489685537, 0, 0, 0, 0, 0, 0, 0,
  0, 40640201490, 45489685522, 0, 0, 0, 0, 0, 0,
  0, 0, 40640201235, 45489685523, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45486314629, 0, 0, 0,
  0, 0, 0, 0, 0, 40586266710, 45486262358, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1731335301, 0, 0, 0, 2842891397, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2842904662
]⟩, 3, [4, 5, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 58218161, 75851697, 58087601, 1213626801,
  0, 0, 0, 0, 0, 75982258, 58218162, 75851698, 58087602,
  1213626802, 0, 0, 0, 0, 0, 75982259, 0, 75851699,
  0, 1213626803, 0, 0, 0, 0, 0, 0, 79059059,
  0, 79189619, 0, 0, 75982257, 75982258, 75982259, 0, 0,
  75871859, 0, 76240499, 75872627, 1213966707, 58218161, 58218162, 0, 79059059,
  75871859, 0, 75852659, 0, 1213643123, 0, 75851697, 75851698, 75851699,
  0, 0, 75852659, 0, 0, 0, 0, 58087601, 58087602,
  0, 79189619, 76240499, 0, 0, 0, 0, 76261747, 1213626801,
  1213626802, 1213626803, 0, 75872627, 1213643123, 0, 0, 0, 0,
  0, 0, 0, 0, 1213966707, 0, 0, 76261747, 0,
  0, 0, 0, 0, 0, 58088625, 75852977, 1213627569, 929402033,
  0, 0, 0, 0, 0, 0, 58088626, 75852978, 1213627570,
  929402034, 0, 0, 0, 0, 0, 0, 1215716531, 75852979,
  1213627571, 0, 0, 0, 0, 0, 0, 0, 79451763,
  1271289971, 0, 1271420531, 0, 79473011, 58088385, 58088386, 1215716291, 80434803,
  0, 1213974131, 75873395, 1221285491, 1213974899, 0, 75852737, 75852738, 75852739,
  1287018611, 1214035571, 0, 1213643891, 76330611, 0, 0, 1213627329, 1213627330,
  1213627331, 0, 75877235, 1213647731, 0, 0, 0, 0, 929401793,
  929401794, 0, 1287149171, 1220302451, 76269171, 0, 0, 76269939, 1220323699,
  0, 0, 0, 0, 1214036339, 0, 0, 76331379, 0,
  0, 0, 0, 0, 80456051, 0, 0, 0, 1221306739
]⟩
  edges := 15
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed34 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609551790399, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727834968865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727834968850, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727834968595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40640201505, 45487772449, 0, 0, 0, 0, 0, 0, 0,
  0, 40640201490, 45487772434, 0, 0, 0, 0, 0, 0,
  0, 0, 40640201235, 45489685523, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45487362902, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2842956630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843104072
]⟩, 3, [5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 74995377, 75851697, 74864817, 55998897,
  0, 0, 0, 0, 0, 75982258, 74995378, 75851698, 74864818,
  55998898, 0, 0, 0, 0, 0, 75982259, 74995379, 75851699,
  74864819, 1213626803, 0, 0, 0, 0, 0, 0, 79067219,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 0, 0, 75995987, 75082579, 74995377, 74995378, 74995379, 79067219,
  75983699, 0, 76002899, 75019859, 75085395, 0, 75851697, 75851698, 75851699,
  0, 0, 76002899, 0, 76248659, 0, 0, 74864817, 74864818,
  74864819, 79197779, 0, 75019859, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 1213626803, 79263315, 75995987, 75085395, 0, 1220114003, 0, 0,
  0, 0, 0, 1269397075, 75082579, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 74865841, 75852977, 55999665, 1197837489,
  0, 0, 0, 0, 0, 0, 74865842, 75852978, 55999666,
  1197837490, 0, 0, 0, 0, 0, 0, 74865843, 75852979,
  1213627571, 1197837491, 0, 0, 0, 0, 0, 0, 0,
  1271298131, 79459923, 1271428691, 1271494227, 0, 74865601, 74865602, 74865603, 0,
  0, 74894163, 76008275, 75025235, 75090771, 0, 75852737, 75852738, 75852739,
  1287026771, 74890323, 0, 75282003, 76330579, 0, 0, 55999425, 55999426,
  1213627331, 80442963, 76004435, 75220563, 0, 1221293651, 0, 0, 1197837249,
  1197837250, 1197837251, 1287157331, 75021395, 76269139, 1220310611, 0, 0, 0,
  0, 0, 0, 1287222867, 75086931
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed35 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609585213631, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727783597345, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727780197970, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727869367315, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727869367060, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727837847845, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40588829985, 45489865505, 0, 0, 0, 0, 0, 0, 0,
  0, 40585430610, 45489865490, 0, 0, 0, 0, 0, 0,
  0, 0, 40674599955, 45489865235, 0, 0, 0, 0, 0,
  0, 0, 0, 40674599700, 45491835412, 0, 0, 0, 0,
  0, 0, 0, 0, 40643080485, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45486445142, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 1988374821, 2255700261, 0, 0, 0, 0,
  0, 0, 0, 0, 2017661526, 2268336726, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2253537591
]⟩, 3, [4, 5, 6, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 39225265, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  75921842, 0, 0, 0, 0, 0, 75982259, 0, 62359122,
  62420562, 62486098, 0, 0, 0, 0, 0, 78997619, 0,
  79136338, 79197778, 79263314, 0, 75982257, 75982258, 75982259, 78997619, 0,
  75983698, 75922258, 58100562, 1214749522, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 39225265, 0, 62359122,
  79136338, 75922258, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 58100562, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  75921842, 62486098, 79263314, 1214749522, 58308178, 0, 1220114002, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 39226545,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 75922610,
  58100914, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79451763,
  79456371, 79459922, 1271428690, 0, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 1214761810, 929614674, 0, 0, 75983809, 75983810, 75983811,
  80439411, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 75922370,
  63665746, 80442962, 1214757970, 58443346, 0, 1221293650, 0, 0, 39226305,
  58100674, 1018721874, 1287157330, 929610834, 76269138, 1220310610
]⟩
  edges := 33
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed36 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609568567615, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727869371425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727869371410, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727869370900, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727797806440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40674604065, 45491835681, 0, 0, 0, 0, 0, 0, 0,
  0, 40674604050, 45491835666, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 40674603540, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 45487362902, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40603039080, 45487306088,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1752441141, 0, 2255757621, 0, 2842960181, 0, 0,
  0, 0, 0, 0, 0, 2269254486, 0, 2842956630, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842965352
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 74999217, 0, 56002481, 55998641, 55998897,
  0, 0, 0, 0, 0, 74999218, 0, 56002482, 55998642,
  55998898, 0, 0, 0, 0, 0, 74999219, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  79136339, 79197779, 79263315, 0, 74999217, 74999218, 74999219, 0, 0,
  75000659, 0, 74877779, 0, 75082579, 0, 0, 0, 0,
  75000659, 0, 0, 75019859, 75085395, 1201321555, 56002481, 56002482, 0,
  79136339, 0, 0, 0, 75204179, 0, 0, 55998641, 55998642,
  0, 79197779, 74877779, 75019859, 75204179, 0, 1201374803, 0, 55998897,
  55998898, 0, 79263315, 0, 75085395, 0, 1201374803, 0, 0,
  0, 0, 0, 0, 75082579, 1201321555, 0, 0, 0,
  0, 0, 0, 0, 0, 74865841, 75001009, 55999665, 56003761,
  0, 0, 0, 0, 0, 0, 74865842, 75001010, 55999666,
  56003762, 0, 0, 0, 0, 0, 0, 74865843, 75001011,
  0, 74878131, 0, 75082931, 0, 0, 0, 0, 0,
  0, 79459923, 1271428691, 0, 0, 74865601, 74865602, 74865603, 0,
  0, 74894163, 0, 1198050131, 75090771, 1201326931, 75000769, 75000770, 75000771,
  0, 74890323, 0, 75282003, 1200404051, 1201452627, 0, 55999425, 55999426,
  0, 80442963, 0, 75220563, 0, 1203537491, 0, 0, 56003521,
  56003522, 74877891, 1287157331, 1198046291, 1200342611, 1204520531, 0, 0, 0,
  0, 0, 0, 0, 75086931, 1201391187, 0, 0, 0,
  0, 0, 0, 75082691, 0, 1201323091
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed37 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609786413247, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867155745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867012690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726193890595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726170691460, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726193890085, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 726174868615, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 10036217745, 14581794705, 0, 23138174865, 27148978065, 0, 35486263185,
  40672388385, 45489660977, 0, 0, 0, 19454309970, 23140530450, 0, 0,
  36391106130, 40672245330, 45387118130, 0, 0, 0, 19454305635, 0, 27150285075,
  0, 35472701715, 38999123235, 45489660947, 0, 0, 0, 0, 23137982340,
  27148785540, 0, 36391052580, 38975924100, 45489660692, 0, 0, 0, 0,
  0, 26651103525, 0, 35490599205, 38999122725, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 36391105110, 40672367190, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 35490439575, 38980101255, 45386769767, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 2017596261, 2271428901, 0, 0, 0, 0,
  0, 0, 0, 0, 2017661526, 2274443830, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2217813351
]⟩, 3, [4, 5, 6, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 45442961, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 62220177, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 78997393, 0,
  0, 79197778, 79263314, 0, 75982257, 45442961, 62220177, 78997393, 0,
  39544721, 56997777, 1219848081, 1215716241, 0, 0, 0, 0, 0,
  39544721, 0, 39237521, 76244881, 75983761, 0, 0, 0, 0,
  0, 56997777, 39237521, 0, 76248658, 39222161, 0, 39221425, 0,
  62420562, 79197778, 1219848081, 76244881, 76248658, 0, 57117585, 0, 39221681,
  0, 62486098, 79263314, 1215716241, 75983761, 39222161, 57117585, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 39222449, 0,
  0, 0, 0, 0, 0, 0, 0, 45901713, 0,
  0, 0, 0, 0, 0, 0, 0, 1002792849, 0,
  62682706, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 79459922, 0, 0, 0, 0, 0, 1018521489, 0,
  0, 0, 39569297, 0, 0, 0, 0, 46884753, 0,
  0, 0, 0, 57395089, 0, 0, 0, 39222209, 0,
  63665746, 80442962, 39630737, 57456529
]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed38 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609786413375, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 726193890610, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726156211795, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726154962820, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726156211765, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23138174865, 27164706705, 0, 35470534545,
  0, 45489665057, 0, 0, 0, 0, 23140530450, 27167062290, 0,
  35489478930, 38999123250, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 35468703315, 38961444435, 45387118163, 0, 0, 0, 0, 23137982340,
  27164514180, 0, 0, 38960195460, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 35468703285, 38961444405, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 36391101270, 40672301910, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45386708327, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 2017596261, 2274443829, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 2274443830, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216768871
]⟩, 3, [4, 5, 6, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  57121457, 0, 0, 0, 0, 45442961, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 62220177, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78997393, 0,
  0, 79197779, 79263315, 0, 75982257, 45442961, 62220177, 78997393, 0,
  56321937, 56997777, 1219848081, 1215716241, 0, 0, 0, 0, 0,
  56321937, 0, 56014737, 76244881, 75983761, 0, 0, 0, 0,
  0, 56997777, 56014737, 0, 76248659, 55999377, 57129617, 55998641, 55998642,
  0, 79197779, 1219848081, 76244881, 76248659, 0, 57117585, 0, 55998897,
  55998898, 0, 79263315, 1215716241, 75983761, 55999377, 57117585, 0, 0,
  57121457, 0, 0, 0, 0, 0, 57129617, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 55999665, 0,
  57121969, 0, 0, 0, 0, 0, 0, 0, 55999666,
  0, 0, 0, 0, 0, 0, 0, 1002792849, 62678929,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 79459923, 79464337, 0, 0, 0, 0, 1018521489, 0,
  0, 901539729, 56346513, 0, 0, 0, 0, 0, 63661969,
  0, 902522769, 0, 57395089, 0, 0, 0, 55999425, 55999426,
  0, 80442963, 56407953, 57456529, 0, 76330897, 57130129, 0, 0,
  0, 0, 80447377, 0, 0, 76269457, 0, 0, 0,
  57121729, 0, 0, 0, 0, 0, 57133969
]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed39 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609786417471, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867347745, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867347730, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726156211795, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726154962820, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726170634085, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 726154962055, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 9485715345, 0, 0, 0, 27164706705, 0, 35470534545,
  40672580385, 45489665057, 0, 0, 14332492050, 0, 23161442610, 27167062290, 0,
  35489478930, 40672580370, 45489665042, 0, 0, 0, 0, 23161442595, 0,
  0, 36390979155, 38961444435, 45387118163, 0, 0, 0, 0, 0,
  27164514180, 0, 36390974820, 38960195460, 45489664532, 0, 0, 0, 0,
  0, 26985697845, 0, 35542078005, 38975866725, 45489594677, 0, 0, 0,
  0, 0, 0, 0, 36391101270, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 35539591575, 38960194695, 45386708327, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 2031297637, 2271486261, 0, 0, 0, 0,
  0, 0, 0, 0, 2017596246, 2274439750, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 2216768871
]⟩, 3, [4, 5, 6, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 45442961, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 62220177, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 78997393, 0,
  0, 79197779, 79263315, 0, 75982257, 45442961, 62220177, 78997393, 0,
  56321937, 73774993, 1219848081, 1215716241, 0, 0, 0, 0, 0,
  56321937, 0, 56014737, 76244881, 75983761, 0, 0, 0, 0,
  0, 73774993, 56014737, 0, 76248659, 55999377, 0, 55998641, 55998642,
  0, 79197779, 1219848081, 76244881, 76248659, 0, 73894801, 0, 55998897,
  55998898, 0, 79263315, 1215716241, 75983761, 55999377, 73894801, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 55999665, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 55999666,
  0, 0, 0, 0, 0, 0, 0, 0, 62678929,
  0, 0, 0, 0, 0, 0, 0, 0, 1271228305,
  0, 79459923, 0, 0, 0, 1215716289, 0, 0, 1286956945,
  0, 0, 56346513, 0, 0, 0, 0, 0, 63661969,
  0, 0, 0, 74172305, 0, 0, 0, 55999425, 55999426,
  0, 80442963, 56407953, 74233745
]⟩
  edges := 39
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed40 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609786409151, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 726172989010, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726193890595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726170691460, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726170634085, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27148978065, 0, 35486263185,
  0, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  35485480530, 38978221650, 45387118162, 0, 0, 0, 0, 0, 27150285075,
  0, 35472701715, 38999123235, 45489660947, 0, 0, 0, 0, 0,
  27148785540, 0, 0, 38975924100, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 35486013285, 38975866725, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 36391105110, 40672367190, 45491688022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45386769767, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2274444069, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2274439766, 2542015062, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  627546801, 0, 0, 0, 0, 45442961, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 62220177, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 78997393, 0,
  0, 79197778, 79263314, 0, 75982257, 45442961, 62220177, 78997393, 0,
  39544721, 0, 1219848081, 1215716241, 0, 0, 0, 0, 0,
  39544721, 0, 39237521, 76244881, 75983761, 0, 0, 0, 0,
  0, 0, 39237521, 0, 76248658, 39222161, 627554961, 39221425, 0,
  62420562, 79197778, 1219848081, 76244881, 76248658, 0, 627542929, 0, 39221681,
  0, 62486098, 79263314, 1215716241, 75983761, 39222161, 627542929, 0, 0,
  627546801, 0, 0, 0, 0, 0, 627554961, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 39222449, 0,
  627547313, 0, 0, 0, 0, 0, 734357393, 45901713, 0,
  0, 0, 0, 0, 0, 0, 0, 1002792849, 0,
  62682706, 0, 0, 0, 0, 0, 0, 0, 1271228305,
  0, 79459922, 79464337, 0, 0, 1215716289, 750086033, 1018521489, 1286956945,
  0, 633104273, 39569297, 0, 0, 0, 0, 46884753, 0,
  0, 634087313, 0, 627820433, 0, 0, 0, 39222209, 0,
  63665746, 80442962, 39630737, 627881873, 0, 76330897, 627555473, 0, 0,
  0, 0, 80447377, 0, 0, 76269457, 0, 0, 0,
  627547073, 0, 0, 0, 0, 0, 627559313
]⟩
  edges := 43
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed41 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609786933567, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 726193890610, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726156211795, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726154962820, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726170634085, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27164706705, 0, 35470534545,
  0, 45489665057, 0, 0, 0, 0, 0, 27167062290, 0,
  35489478930, 38999123250, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 35468703315, 38961444435, 45387118163, 0, 0, 0, 0, 0,
  27164514180, 0, 0, 38960195460, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 35486013285, 38975866725, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 36391101270, 40672301910, 45491688278, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45386708327, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45488480584,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2274443829, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2274435926
]⟩, 3, [4, 5, 7]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 75978417, 0, 55998641, 55998897,
  56072881, 0, 0, 0, 0, 45442961, 45504401, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 62220177, 62281617, 0,
  0, 0, 0, 0, 0, 0, 0, 78997393, 79058833,
  0, 79197779, 79263315, 0, 75982257, 45442961, 62220177, 78997393, 0,
  56321937, 0, 76240785, 1215716241, 0, 75978417, 45504401, 62281617, 79058833,
  56321937, 0, 56014737, 1219909521, 1215654801, 0, 0, 0, 0,
  0, 0, 56014737, 0, 76248659, 55999377, 56081041, 55998641, 55998642,
  0, 79197779, 76240785, 1219909521, 76248659, 0, 56069009, 0, 55998897,
  55998898, 0, 79263315, 1215716241, 1215654801, 55999377, 56069009, 0, 0,
  56072881, 0, 0, 0, 0, 0, 56081041, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 55999665, 0,
  56073393, 0, 0, 0, 0, 0, 45897617, 0, 55999666,
  0, 0, 0, 0, 0, 0, 0, 62674833, 1002854289,
  0, 0, 0, 0, 0, 0, 0, 0, 79452049,
  0, 79459923, 79464337, 0, 0, 1215716289, 46880657, 63657873, 80435089,
  0, 901539729, 56346513, 0, 0, 0, 0, 0, 1018582929,
  0, 902522769, 0, 896255889, 0, 0, 0, 55999425, 55999426,
  0, 80442963, 56407953, 896317329, 0, 76330897, 56081553, 0, 0,
  0, 0, 80447377, 0, 0, 76269457, 0, 0, 0,
  56073153, 0, 0, 0, 0, 0, 56085393
]⟩
  edges := 35
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed42 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609786409535, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726170634085, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726170621560, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489668897, 0, 0, 0, 0, 0, 27187974450, 0,
  35524153650, 0, 45489668882, 0, 0, 0, 0, 0, 27187974435,
  0, 35524153635, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 35486013285, 38975866725, 45384763237, 0, 0, 0,
  0, 0, 0, 0, 36391035990, 0, 45385664630, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45385663847, 0,
  0, 0, 0, 0, 0, 0, 0, 38975854200, 45384750712,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737568837, 0, 2274439749, 2435090277, 0, 0, 0,
  0, 0, 0, 0, 0, 2274436182, 2435991670, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2435077752
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 72775857, 72776113,
  1164417713, 0, 0, 0, 0, 45442961, 0, 0, 72775858,
  72776114, 1164417714, 0, 0, 0, 0, 62220177, 0, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 78997393, 0,
  0, 0, 0, 0, 75982257, 45442961, 62220177, 78997393, 0,
  73099153, 0, 1219848081, 1215716241, 0, 0, 0, 0, 0,
  73099153, 0, 72791953, 76244881, 75983761, 72792721, 0, 0, 0,
  0, 0, 72791953, 0, 0, 72776593, 1164425873, 72775857, 72775858,
  72775859, 0, 1219848081, 76244881, 0, 0, 1164413841, 0, 72776113,
  72776114, 72776115, 0, 1215716241, 75983761, 72776593, 1164413841, 0, 0,
  1164417713, 1164417714, 1164417715, 0, 0, 72792721, 1164425873, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 75984049, 72776881, 1164414129,
  1164418225, 0, 0, 0, 0, 0, 734357393, 0, 72776882,
  0, 1164418226, 0, 0, 0, 0, 0, 1002792849, 0,
  72776883, 0, 1164418227, 0, 0, 0, 0, 0, 1271228305,
  79456145, 0, 79464337, 0, 0, 1215716289, 750086033, 1018521489, 1286956945,
  0, 1169975185, 73123729, 0, 0, 0, 75983809, 0, 0,
  80439185, 1170958225, 0, 1164691345, 0, 72793233, 0, 72776641, 72776642,
  72776643, 0, 73185169, 1164752785, 0, 76330897, 1164426385, 0, 1164413889,
  0, 0, 80447377, 0, 0, 76269457, 0, 0, 0,
  1164417985, 1164417986, 1164417987, 0, 0, 72797073, 1164430225
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed43 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17610054844607, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  726477014065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 726477014035, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726438020965, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27155465265, 0, 0,
  39282246705, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 27155465235,
  0, 0, 39282246675, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 35485030245, 39243253605, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491688022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2215810917, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2217814390, 2542015062, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 75995826, 0, 0, 0, 0, 62220178, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 78997394, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 62220178, 78997394, 0,
  75983698, 0, 1219848082, 75995986, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 76244882, 1215936082, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 0, 76003986, 39221425, 0,
  62420562, 79197778, 1219848082, 76244882, 76248658, 0, 1220114002, 0, 39221681,
  0, 62486098, 79263314, 75995986, 1215936082, 0, 1220114002, 0, 0,
  0, 75995826, 0, 1269397074, 0, 0, 76003986, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 39222449, 627543217,
  0, 0, 0, 0, 0, 0, 1215716530, 75984050, 0,
  0, 75996338, 1215933618, 0, 0, 0, 0, 1002792850, 0,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 1271228306,
  79456146, 79459922, 1271428690, 1271494226, 0, 1215716289, 1215716290, 1018521490, 1286956946,
  0, 1215744850, 76008274, 0, 0, 0, 0, 75983810, 0,
  80439186, 1215741010, 0, 1216132690, 76330578, 0, 0, 39222209, 0,
  63665746, 80442962, 76004434, 1216071250, 0, 1221293650, 76004498, 1216072338, 627542977,
  0, 1018721874, 1287157330, 0, 76269138, 1220310610, 0, 0, 0,
  0, 75996098, 0, 1287222866, 0, 0, 76008338, 0, 0,
  0, 0, 1215933378, 0, 0, 0, 0, 1216133778
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed44 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17610054844991, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726438020965, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726438008440, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27187974705, 0, 35524153905,
  0, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489668882, 0, 0, 0, 0, 0, 27187974675,
  0, 35524153875, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 35485030245, 39243253605, 45400491877, 0, 0, 0,
  0, 0, 0, 0, 36392080470, 0, 45402376310, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45402375527, 0,
  0, 0, 0, 0, 0, 0, 0, 39243241080, 45400479352,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737634117, 0, 2274505029, 2450818917, 0, 0, 0,
  0, 0, 0, 0, 0, 2274497622, 2452703350, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2450806392
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 72775857, 72776113,
  1164417713, 0, 0, 0, 0, 75982258, 0, 0, 72775858,
  72776114, 1164417714, 0, 0, 0, 0, 62220178, 0, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 78997394, 0,
  0, 0, 0, 0, 75982257, 75982258, 62220178, 78997394, 0,
  73099154, 0, 1219848082, 1215716242, 0, 0, 0, 0, 0,
  73099154, 0, 72791954, 76244882, 75983762, 72792722, 0, 0, 0,
  0, 0, 72791954, 0, 0, 72776594, 1164425874, 72775857, 72775858,
  72775859, 0, 1219848082, 76244882, 0, 0, 1164413842, 0, 72776113,
  72776114, 72776115, 0, 1215716242, 75983762, 72776594, 1164413842, 0, 0,
  1164417713, 1164417714, 1164417715, 0, 0, 72792722, 1164425874, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 72776881, 0,
  1164418225, 0, 0, 0, 0, 0, 1215716530, 75984050, 72776882,
  1164414130, 1164418226, 0, 0, 0, 0, 0, 1002792850, 0,
  72776883, 0, 1164418227, 0, 0, 0, 0, 0, 1271228306,
  79456146, 0, 79464338, 0, 0, 1215716289, 1215716290, 1018521490, 1286956946,
  0, 1169975186, 73123730, 0, 0, 0, 0, 75983810, 0,
  80439186, 1170958226, 0, 1164691346, 0, 72793234, 0, 72776641, 72776642,
  72776643, 0, 73185170, 1164752786, 0, 76330898, 1164426386, 0, 0,
  1164413890, 0, 80447378, 0, 0, 76269458, 0, 0, 0,
  1164417985, 1164417986, 1164417987, 0, 0, 72797074, 1164430226
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed45 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17610591715519, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  726730761505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 726676305490, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 726674007940, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726689679205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27150285105, 0, 35493733665,
  39535994145, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  35454023250, 39481538130, 45420672594, 0, 0, 0, 0, 0, 27146880915,
  0, 35452708755, 0, 45489660947, 0, 0, 0, 0, 0,
  27146819460, 0, 0, 39479240580, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 35468318565, 39494911845, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 36393194070, 40672367190, 45491688022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45420193127, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2274574629, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2274562646, 2542015062, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 1000961618, 0, 0, 0, 0, 78997395, 0,
  0, 79197778, 79263314, 0, 75982257, 75982258, 75982259, 78997395, 0,
  75983698, 0, 60263250, 75995986, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 964212306, 1215936082, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 60520018, 967538258, 39221425, 0,
  62420562, 79197778, 60263250, 964212306, 76248658, 0, 968390226, 0, 39221681,
  0, 62486098, 79263314, 75995986, 1215936082, 60520018, 968390226, 0, 0,
  0, 0, 1000961618, 0, 0, 0, 967538258, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 39222449, 0,
  0, 0, 0, 0, 0, 0, 1215716530, 75984050, 0,
  0, 0, 0, 0, 0, 0, 0, 1215716531, 0,
  62682706, 0, 1003058770, 0, 0, 0, 0, 0, 1271228307,
  0, 79459922, 1271428690, 0, 0, 1215716289, 1215716290, 1215716291, 1286956947,
  0, 1215744850, 76008274, 0, 0, 0, 0, 75983810, 0,
  0, 1215741010, 0, 1216132690, 0, 0, 0, 39222209, 0,
  63665746, 80442962, 76004434, 1216071250, 0, 1221293650, 969635410, 0, 0,
  0, 0, 1287157330, 0, 0, 1220310610, 0, 0, 0,
  0, 0, 1018787410, 0, 0, 0, 968652370
]⟩
  edges := 43
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed46 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17610591715903, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726689679205, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 726689666680, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27187974945, 0, 35524154145,
  0, 45489668897, 0, 0, 0, 0, 0, 27187974930, 0,
  35524154130, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 35468318565, 39494911845, 45417269093, 0, 0, 0,
  0, 0, 0, 0, 36393063510, 0, 45418104950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45418104167, 0,
  0, 0, 0, 0, 0, 0, 0, 39494899320, 45417256568,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1737695557, 0, 2274566469, 2467596133, 0, 0, 0,
  0, 0, 0, 0, 0, 2274563158, 2468431990, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2467583608
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 72775857, 72776113,
  1164417713, 0, 0, 0, 0, 75982258, 0, 0, 72775858,
  72776114, 1164417714, 0, 0, 0, 0, 75982259, 0, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 78997395, 0,
  0, 0, 0, 0, 75982257, 75982258, 75982259, 78997395, 0,
  73099155, 0, 1219848083, 1215716243, 0, 0, 0, 0, 0,
  73099155, 0, 72791955, 76244883, 75983763, 72792723, 0, 0, 0,
  0, 0, 72791955, 0, 0, 72776595, 1164425875, 72775857, 72775858,
  72775859, 0, 1219848083, 76244883, 0, 0, 1164413843, 0, 72776113,
  72776114, 72776115, 0, 1215716243, 75983763, 72776595, 1164413843, 0, 0,
  1164417713, 1164417714, 1164417715, 0, 0, 72792723, 1164425875, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 72776881, 0,
  1164418225, 0, 0, 0, 0, 0, 1215716530, 0, 72776882,
  0, 1164418226, 0, 0, 0, 0, 0, 1215716531, 75984051,
  72776883, 1164414131, 1164418227, 0, 0, 0, 0, 0, 1271228307,
  79456147, 0, 79464339, 0, 0, 1215716289, 1215716290, 1215716291, 1286956947,
  0, 1169975187, 73123731, 0, 0, 0, 0, 0, 75983811,
  80439187, 1170958227, 0, 1164691347, 0, 72793235, 0, 72776641, 72776642,
  72776643, 0, 73185171, 1164752787, 0, 76330899, 1164426387, 0, 0,
  0, 1164413891, 80447379, 0, 0, 76269459, 0, 0, 0,
  1164417985, 1164417986, 1164417987, 0, 0, 72797075, 1164430227
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed47 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17611665457343, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727065186865, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727065186835, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 35592229425,
  39870419505, 45441574177, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 35592229395, 39870419475, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 36394177110, 40672367190, 45491688022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45435921767, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2274636069, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2274628182, 2542015062, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 75995826, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 0, 77040466, 75995986, 1215933266, 0, 0, 0, 0,
  75983698, 0, 76002898, 1232647762, 1215936082, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 77297234, 1235973714, 39221425, 0,
  62420562, 79197778, 77040466, 1232647762, 76248658, 0, 1236825682, 0, 39221681,
  0, 62486098, 79263314, 75995986, 1215936082, 77297234, 1236825682, 0, 0,
  0, 75995826, 0, 1269397074, 1215933266, 0, 1235973714, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 75984049, 39222449, 0,
  0, 0, 0, 0, 0, 0, 1215716530, 75984050, 0,
  77040818, 75996338, 1215933618, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 79459922, 1271428690, 1271494226, 0, 1215716289, 1215716290, 1215716291, 0,
  0, 1215744850, 76008274, 1232653138, 1215941458, 0, 75983809, 75983810, 75983811,
  0, 1215741010, 0, 1216132690, 0, 0, 0, 39222209, 0,
  63665746, 80442962, 76004434, 1216071250, 0, 1221293650, 1238070866, 0, 0,
  77040578, 0, 1287157330, 1232649298, 0, 1220310610, 0, 0, 0,
  0, 75996098, 0, 1287222866, 1215937618, 0, 1237087826, 0, 0,
  0, 0, 1215933378
]⟩
  edges := 27
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed48 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17611657069119, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727013884705, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727013884690, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 726958049125, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27189019425, 0, 0,
  39819117345, 45489668897, 0, 0, 0, 0, 0, 27189019410, 0,
  0, 39819117330, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 35199948645, 39763281765, 45491626309, 0, 0, 0,
  0, 0, 0, 0, 0, 40671253590, 45491622998, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668408,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736646981, 0, 2199164773, 2541953349, 0, 0, 0,
  0, 0, 0, 0, 0, 2199996790, 2541950038, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995448
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 72775857, 72776113,
  0, 0, 0, 0, 0, 59205042, 0, 0, 72775858,
  72776114, 0, 0, 0, 0, 0, 77030835, 0, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 78997379, 0,
  0, 0, 0, 79337347, 59205041, 59205042, 77030835, 78997379, 0,
  73099139, 0, 1232493443, 1236625283, 0, 0, 0, 0, 0,
  73099139, 0, 72791939, 77032323, 77293443, 0, 0, 0, 0,
  0, 0, 72791939, 0, 72776579, 0, 77248387, 72775857, 72775858,
  72775859, 0, 1232493443, 77032323, 72776579, 0, 1164417923, 0, 72776113,
  72776114, 72776115, 0, 1236625283, 77293443, 0, 1164417923, 0, 0,
  0, 0, 1164417715, 79337347, 0, 0, 77248387, 0, 0,
  0, 0, 0, 0, 0, 947281073, 0, 72776881, 1164414129,
  0, 0, 0, 0, 0, 0, 947281074, 0, 72776882,
  1164414130, 0, 0, 0, 0, 0, 0, 1232493747, 77032627,
  72776883, 1164414131, 1164418227, 0, 0, 0, 0, 0, 1271228291,
  79456131, 0, 0, 79468419, 1271568259, 947280833, 947280834, 1232493507, 1286956931,
  0, 1169975171, 73123715, 0, 0, 0, 0, 0, 77032387,
  80439171, 1170958211, 0, 1164691331, 72793219, 0, 0, 72776641, 72776642,
  72776643, 0, 73185155, 1164752771, 0, 1164426371, 77379459, 1236055939, 1164413889,
  1164413890, 1164413891, 0, 0, 72797059, 1164430211, 0, 0, 0,
  0, 0, 1164417987, 80451459, 0, 0, 77318019, 0, 0,
  0, 0, 0, 0, 1287296899, 0, 0, 1235994499
]⟩
  edges := 31
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed49 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17613812940991, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727300195105, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727300195090, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727300194835, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27270857505, 0, 0,
  40105427745, 45456262177, 0, 0, 0, 0, 0, 27270857490, 0,
  0, 40105427730, 45456262162, 0, 0, 0, 0, 0, 27270857235,
  0, 0, 40105427475, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 35485014390, 40672367190, 45491688022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45451777159, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2017661526, 2215795062, 2542015062, 0, 0,
  0, 0, 0, 0, 0, 0, 2217813351, 2502104199, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [5, 6, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 1215911601, 0, 39221425, 1215715761,
  0, 0, 0, 0, 0, 75982258, 1215911602, 0, 0,
  1215715762, 0, 0, 0, 0, 0, 75982259, 62290258, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 79067474,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 0, 0, 75995986, 1215933266, 1215911601, 1215911602, 62290258, 79067474,
  75983698, 0, 76002898, 1219918162, 1215936082, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 76003666, 1216063826, 39221425, 0,
  62420562, 79197778, 0, 1219918162, 76248658, 0, 1220114002, 0, 1215715761,
  1215715762, 62486098, 79263314, 75995986, 1215936082, 76003666, 1220114002, 0, 0,
  0, 0, 0, 1269397074, 1215933266, 0, 1216063826, 0, 0,
  0, 0, 0, 0, 0, 1215716529, 0, 39222449, 627543217,
  0, 0, 0, 0, 0, 0, 1215716530, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1215716531, 0,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 0,
  1271298386, 79459922, 1271428690, 1271494226, 0, 1215716289, 1215716290, 1215716291, 0,
  0, 1215744850, 76008274, 0, 1215941458, 0, 0, 0, 0,
  1287027026, 1215741010, 0, 1216132690, 0, 0, 0, 39222209, 0,
  63665746, 80442962, 76004434, 1216071250, 0, 1221293650, 1216072018, 0, 627542977,
  0, 1018721874, 1287157330, 0, 0, 1220310610, 0, 0, 0,
  0, 0, 0, 1287222866, 1215937618, 0, 1216133458
]⟩
  edges := 27
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed50 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17613804552767, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727300191265, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727300191250, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 727300190740, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 27270853665, 0, 0,
  40105423905, 45489668897, 0, 0, 0, 0, 0, 27270853650, 0,
  0, 40105423890, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  27270853140, 0, 0, 40105423380, 45456261908, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491626309, 0, 0, 0,
  0, 0, 0, 0, 35199932790, 40671253590, 45491622998, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 45453808519, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668408,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 2016547926, 2199148918, 2541950038, 0, 0,
  0, 0, 0, 0, 0, 0, 2199995751, 2504135559, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995448
]⟩, 3, [5, 6, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 947476145, 0, 72775857, 947280305,
  0, 0, 0, 0, 0, 59205042, 947476146, 0, 72775858,
  947280306, 0, 0, 0, 0, 0, 0, 72971955, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 78997379, 1264949123,
  0, 0, 1268082563, 0, 59205041, 59205042, 0, 78997379, 0,
  73099139, 0, 0, 73111427, 1169856387, 947476145, 947476146, 72971955, 1264949123,
  73099139, 0, 72791939, 1167551363, 1167812483, 0, 0, 0, 0,
  0, 0, 72791939, 0, 72776579, 72988547, 1167767427, 72775857, 72775858,
  72775859, 0, 0, 1167551363, 72776579, 0, 1164417923, 0, 947280305,
  947280306, 72776115, 1268082563, 73111427, 1167812483, 72988547, 1164417923, 0, 0,
  0, 0, 1164417715, 0, 1169856387, 0, 1167767427, 0, 0,
  0, 0, 0, 0, 0, 947281073, 0, 72776881, 1164414129,
  0, 0, 0, 0, 0, 0, 947281074, 0, 72776882,
  1164414130, 0, 0, 0, 0, 0, 0, 0, 1167551667,
  72776883, 1164414131, 1164418227, 0, 0, 0, 0, 0, 1271228291,
  0, 0, 0, 0, 0, 947280833, 947280834, 0, 1286956931,
  0, 1169975171, 73123715, 0, 1169987459, 0, 0, 0, 1167551427,
  0, 1170958211, 0, 1164691331, 0, 0, 0, 72776641, 72776642,
  72776643, 0, 73185155, 1164752771, 0, 1164426371, 1167898499, 0, 1164413889,
  1164413890, 1164413891, 0, 0, 0, 1164430211, 0, 0, 0,
  0, 0, 1164417987, 0, 1170970499, 0, 1167837059
]⟩
  edges := 27
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed51 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17746956931135, ⟨#[
  0, 0, 0, 0, 370248489505, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 370194020770, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 370192062340, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 582406640485, 662013511525, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 23212991537, 26651105825, 0, 35490601505,
  41377363505, 0, 0, 0, 0, 0, 23140530594, 26596637090, 0,
  35453827490, 0, 0, 0, 0, 0, 0, 23212991507, 0,
  0, 35453048675, 41373960035, 0, 0, 0, 0, 0, 23212991252,
  26594678660, 0, 0, 41373886340, 0, 0, 0, 0, 0,
  0, 0, 32650826597, 36400403301, 40672301925, 45491688293, 0, 0, 0,
  0, 0, 0, 0, 36400415030, 41375844470, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 41376888440, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2275025206, 0, 2843230518, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2843095368
]⟩, 3, [5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 0, 44660401, 0, 44660913, 0,
  57121457, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 57121458, 0, 0, 0, 0, 995522978, 62290338, 0,
  62421410, 0, 75995827, 0, 0, 0, 0, 0, 79067554,
  0, 79198626, 0, 79337315, 0, 0, 995522978, 0, 0,
  0, 911964578, 0, 0, 0, 44660401, 0, 62290338, 79067554,
  0, 0, 57375138, 1219918242, 1215740322, 75983778, 0, 0, 0,
  0, 911964578, 57375138, 0, 76249506, 57129378, 0, 44660913, 0,
  62421410, 79198626, 0, 1219918242, 76249506, 0, 913881506, 57117602, 0,
  0, 0, 0, 0, 1215740322, 57129378, 913881506, 0, 57121698,
  57121457, 57121458, 75995827, 79337315, 0, 75983778, 0, 57117602, 57121698,
  0, 0, 0, 0, 0, 0, 0, 44661937, 0,
  0, 913943729, 0, 0, 0, 0, 0, 0, 0,
  0, 57121970, 913943730, 0, 0, 0, 0, 0, 1002863010,
  62683554, 0, 0, 1215933619, 0, 0, 0, 0, 0,
  0, 79460770, 1271429538, 0, 1271568227, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 1018591650,
  0, 0, 0, 918321570, 0, 0, 0, 44661697, 0,
  63666594, 80443810, 0, 919304610, 0, 1221294498, 914082210, 57130146, 0,
  0, 0, 1287158178, 0, 0, 1220311458, 0, 0, 0,
  0, 57121730, 0, 0, 0, 0, 914143650, 0, 0,
  913947810, 913943489, 913943490, 1215933379, 1287296867, 0, 0, 57133986, 0,
  913951650
]⟩
  edges := 23
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed52 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17746956927167, ⟨#[
  0, 0, 0, 0, 0, 434506269745, 0, 0, 662052504625,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 434506269715, 0,
  0, 662052504595, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 567760557925, 662013511525, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 35485034870, 40672367190, 45491688022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2215815542, 2542015062, 2843230806, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272,
  2843103816, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2721138809
]⟩, 2, [5, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 0,
  627546801, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 75995826, 0, 0, 0, 0, 995522978, 0, 0,
  62420562, 0, 1000961618, 0, 0, 0, 0, 1263958434, 79067554,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 995522978, 1263958434, 0,
  75983698, 0, 0, 0, 1215933266, 0, 0, 0, 79067554,
  75983698, 0, 76002898, 1219918242, 1215936082, 0, 0, 0, 0,
  0, 0, 76002898, 0, 76248658, 76003746, 0, 39221425, 0,
  62420562, 79197778, 0, 1219918242, 76248658, 0, 1220114002, 0, 0,
  0, 0, 79263314, 0, 1215936082, 76003746, 1220114002, 0, 75996066,
  627546801, 75995826, 1000961618, 1269397074, 1215933266, 0, 0, 0, 75996066,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1215937698, 0, 0, 0, 0, 0, 0, 0, 0,
  1215941538
]⟩
  edges := 21
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed53 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨18159265399359, ⟨#[
  0, 0, 0, 0, 0, 435043140385, 0, 0, 662589375265,
  0, 0, 0, 0, 0, 0, 435043140370, 0, 0,
  662589375250, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 563199252325, 662533539685, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727866020950, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834698040, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 35199953270, 40671253590, 45491622998, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639930680, 45489668408,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 2199169398, 2541950038, 2843227222, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539995448,
  2843104312, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 2753640569
]⟩, 2, [5, 7, 8, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 59205041, 0, 0, 72775857, 0,
  1164417713, 0, 0, 0, 0, 59205042, 0, 0, 72775858,
  0, 1164417714, 0, 0, 0, 0, 1251435955, 78214835, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 78997379, 0,
  0, 0, 0, 79337347, 59205041, 59205042, 1251435955, 78997379, 0,
  73099139, 0, 0, 0, 1253402499, 0, 0, 78214835, 0,
  73099139, 0, 72791939, 1251437443, 1251698563, 0, 0, 0, 0,
  0, 0, 72791939, 0, 72776579, 78231427, 0, 72775857, 72775858,
  72775859, 0, 0, 1251437443, 72776579, 0, 1164417923, 0, 0,
  0, 72776115, 0, 0, 1251698563, 78231427, 1164417923, 0, 78354307,
  1164417713, 1164417714, 1164417715, 79337347, 1253402499, 0, 0, 0, 78354307,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  1254856579, 0, 0, 0, 0, 0, 0, 0, 0,
  1253873539
]⟩
  edges := 19
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed54 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518107071, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867151905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867012450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867008595, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867134565, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867012390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672384545, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  0, 40672245090, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 40672241235, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672367205, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672245030, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45486514504,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2215867941, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2542022950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2536841544
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002658, 58242402, 75995986, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 76002658, 76002898, 0, 76248658, 0, 0, 39221425, 55998642,
  62420562, 79197778, 58242402, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  55998898, 62486098, 79263314, 75995986, 58308178, 0, 1220114002, 0, 0,
  0, 0, 0, 1269397074, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 40340657,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 55999666,
  895978674, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 76008274, 58248018, 0, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 55999426,
  63665746, 80442962, 76004434, 58443346, 0, 1221293650, 0, 0, 40340417,
  895978434, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  0, 0, 0, 1287222866
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed55 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518107327, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867286065, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867286035, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867134565, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672518705, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 40672518675, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 40672367205, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2215867941, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2268153126, 2542022950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 72775858,
  72776114, 1164417714, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002658, 58242402, 75995986, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 76002658, 76002898, 0, 76248658, 0, 0, 39221425, 72775858,
  62420562, 79197778, 58242402, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  72776114, 62486098, 79263314, 75995986, 58308178, 0, 1220114002, 0, 0,
  0, 1164417714, 0, 1269397074, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 40340657,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 72776882,
  1164414130, 1164418226, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 76008274, 58248018, 0, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 72776642,
  63665746, 80442962, 76004434, 58443346, 0, 1221293650, 0, 0, 40340417,
  1164413890, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  0, 1164417986, 0, 1287222866
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed56 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518107455, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867151905, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867012450, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867286035, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867134565, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867273510, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672384545, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 40672245090, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 40672518675, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672367205, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672506150, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489467720,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2271363381, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2268414246, 2542022950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539794760
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  72775859, 72776115, 0, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 79337314, 75982257, 75982258, 75982259, 0, 0,
  75983699, 76002658, 58242402, 58307938, 0, 0, 0, 0, 0,
  75983699, 0, 76002899, 72792179, 75996002, 0, 0, 0, 0,
  0, 76002658, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  72775859, 79197779, 58242402, 72792179, 76248659, 0, 76257122, 0, 55998897,
  55998898, 72776115, 79263315, 58307938, 75996002, 0, 76257122, 0, 0,
  0, 0, 0, 79337314, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 55999665, 40340657,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 55999666,
  895978674, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  72776883, 62687074, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459923, 79464290, 79468386, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 1215744851, 58504546, 76330338, 0, 0, 75983809, 75983810, 75983811,
  0, 1215741011, 0, 76008290, 58248034, 0, 0, 55999425, 55999426,
  72776643, 80442963, 58443106, 76004450, 0, 76330850, 0, 0, 40340417,
  895978434, 63670114, 80447330, 76268898, 58244194, 76269410, 0, 0, 0,
  0, 0, 0, 80451426
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed57 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518105791, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867139425, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867135570, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867086355, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867138405, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672372065, 45489660977, 0, 0, 0, 0, 0, 0, 0,
  0, 40672368210, 45486446162, 0, 0, 0, 0, 0, 0,
  0, 0, 40672318995, 45489660947, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 40672371045, 45491695909, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491696150, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2218221861, 2542022949, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2542023190, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 79337313, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002657, 58242401, 58307937, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 75996001, 0, 0, 0, 0,
  0, 76002657, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 58242401, 58242642, 76248658, 0, 76257121, 0, 39221681,
  0, 62486098, 79263314, 58307937, 75996001, 0, 76257121, 0, 0,
  0, 0, 0, 79337313, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 627543217,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 0,
  45909857, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 62687073, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 79464289, 79468385, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 58504545, 76330337, 0, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 76008289, 58248033, 0, 0, 39222209, 0,
  63665746, 80442962, 58443105, 76004449, 0, 76330849, 0, 0, 627542977,
  46892897, 63670113, 80447329, 76268897, 58244193, 76269409, 0, 0, 0,
  0, 0, 0, 80451425
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed58 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518109503, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867286305, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867286290, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867069285, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672518945, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 40672518930, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672301925, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491691830, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489529160,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2271420741, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2268206166, 2542018870, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539856200
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  72775859, 72776115, 1164417715, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 1269397075, 75982257, 75982258, 75982259, 0, 0,
  75983699, 76002659, 73107299, 75995987, 0, 0, 0, 0, 0,
  75983699, 0, 76002899, 72792179, 1215936083, 0, 0, 0, 0,
  0, 76002659, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  72775859, 79197779, 73107299, 72792179, 76248659, 0, 1220114003, 0, 55998897,
  55998898, 72776115, 79263315, 75995987, 1215936083, 0, 1220114003, 0, 0,
  0, 0, 1164417715, 1269397075, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 55999665, 57117873,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 55999666,
  57117874, 0, 0, 0, 0, 0, 0, 1215716531, 75984051,
  72776883, 1164414131, 1164418227, 0, 0, 0, 0, 0, 79451763,
  0, 79459923, 1271428691, 1271494227, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 1215744851, 76008275, 76330339, 0, 0, 75983809, 75983810, 75983811,
  0, 1215741011, 0, 1216132691, 76330579, 0, 0, 55999425, 55999426,
  72776643, 80442963, 76004435, 1216071251, 0, 1221293651, 0, 0, 57117633,
  57117634, 1164413891, 1287157331, 76268899, 76269139, 1220310611, 0, 0, 0,
  0, 0, 1164417987, 1287222867
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed59 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518115007, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867347505, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867347475, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867134565, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867134550, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834571080, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672580145, 45486466337, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45486261842, 0, 0, 0, 0, 0, 0,
  0, 0, 40672580115, 45491708435, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489660692, 0, 0, 0, 0,
  0, 0, 0, 0, 40672367205, 45489598757, 0, 0, 0,
  0, 0, 0, 0, 0, 40672367190, 45491695910, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639803720, 45489660232,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716581, 0, 2271490341, 2539925797, 0, 0, 0,
  0, 0, 0, 0, 0, 2268336726, 2542022950, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539987272
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 39221425, 39221681,
  0, 0, 0, 0, 0, 75982258, 0, 0, 0,
  0, 73898674, 0, 0, 0, 0, 75982259, 0, 0,
  62420562, 62486098, 0, 0, 0, 0, 0, 0, 0,
  0, 79197778, 79263314, 1269397074, 75982257, 75982258, 75982259, 0, 0,
  75983698, 76002658, 73894738, 73898834, 0, 0, 0, 0, 0,
  75983698, 0, 76002898, 58242642, 58308178, 0, 0, 0, 0,
  0, 76002658, 76002898, 0, 76248658, 0, 0, 39221425, 0,
  62420562, 79197778, 73894738, 58242642, 76248658, 0, 1220114002, 0, 39221681,
  0, 62486098, 79263314, 73898834, 58308178, 0, 1220114002, 0, 0,
  0, 73898674, 0, 1269397074, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 39222449, 40340657,
  0, 0, 0, 0, 0, 0, 58088626, 75984050, 0,
  73895090, 73899186, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682706, 1002993234, 0, 0, 0, 0, 0, 0, 79451763,
  0, 79459922, 1271428690, 1271494226, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116946, 73911122, 58248018, 0, 0, 75983809, 75983810, 75983811,
  0, 58113106, 0, 58504786, 76330578, 0, 0, 39222209, 0,
  63665746, 80442962, 73907282, 58443346, 0, 1221293650, 0, 0, 40340417,
  73894850, 1018721874, 1287157330, 58244178, 76269138, 1220310610, 0, 0, 0,
  0, 73898946, 0, 1287222866
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed60 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518104959, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867138390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489656867, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491696149, 0, 0, 0,
  0, 0, 0, 0, 0, 40672371030, 45486448982, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716821, 0, 2216769381, 2542023189, 0, 0, 0,
  0, 0, 0, 0, 0, 2268340566, 2536776022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  895982257, 0, 0, 0, 0, 75982258, 0, 0, 45643345,
  45708881, 732526161, 0, 0, 0, 0, 75982259, 0, 0,
  62420561, 62486097, 1000961617, 0, 0, 0, 0, 0, 0,
  0, 79197777, 79263313, 1269397073, 75982257, 75982258, 75982259, 0, 0,
  75983697, 0, 76240499, 75995985, 58305361, 0, 0, 0, 0,
  75983697, 0, 76002897, 58242641, 58308177, 0, 0, 0, 0,
  0, 0, 76002897, 0, 76248657, 0, 0, 55998641, 45643345,
  62420561, 79197777, 76240499, 58242641, 76248657, 0, 1220114001, 0, 55998897,
  45708881, 62486097, 79263313, 75995985, 58308177, 0, 1220114001, 0, 0,
  895982257, 732526161, 1000961617, 1269397073, 58305361, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 55999665, 895978673,
  895982769, 0, 0, 0, 0, 0, 58088626, 75984050, 45905489,
  734557777, 734623313, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682705, 1002993233, 1003058769, 0, 0, 0, 0, 0, 79451763,
  0, 79459921, 1271428689, 1271494225, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116945, 76008273, 58248017, 58313553, 0, 75983809, 75983810, 75983811,
  0, 58113105, 0, 58504785, 76330577, 0, 0, 55999425, 46888529,
  63665745, 80442961, 76004433, 58443345, 0, 1221293649, 0, 0, 895978433,
  750286417, 1018721873, 1287157329, 58244177, 76269137, 1220310609, 0, 0, 0,
  895982529, 750351953, 1018787409, 1287222865, 58309713
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed61 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518105215, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867138390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834505800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 45489668897, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489668882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489668627, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489656612, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 45491696149, 0, 0, 0,
  0, 0, 0, 0, 0, 40672371030, 45486448982, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639738440, 45489656392,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716821, 0, 2216769381, 2542023189, 0, 0, 0,
  0, 0, 0, 0, 0, 2268340566, 2536776022, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539983432
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 72775857, 72776113,
  1164417713, 0, 0, 0, 0, 75982258, 0, 0, 45643345,
  45708881, 732526161, 0, 0, 0, 0, 75982259, 0, 0,
  62420561, 62486097, 1000961617, 0, 0, 0, 0, 0, 0,
  0, 79197777, 79263313, 1269397073, 75982257, 75982258, 75982259, 0, 0,
  75983697, 0, 76240499, 75995985, 58305361, 0, 0, 0, 0,
  75983697, 0, 76002897, 58242641, 58308177, 0, 0, 0, 0,
  0, 0, 76002897, 0, 76248657, 0, 0, 72775857, 45643345,
  62420561, 79197777, 76240499, 58242641, 76248657, 0, 1220114001, 0, 72776113,
  45708881, 62486097, 79263313, 75995985, 58308177, 0, 1220114001, 0, 0,
  1164417713, 732526161, 1000961617, 1269397073, 58305361, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 72776881, 1164414129,
  1164418225, 0, 0, 0, 0, 0, 58088626, 75984050, 45905489,
  734557777, 734623313, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682705, 1002993233, 1003058769, 0, 0, 0, 0, 0, 79451763,
  0, 79459921, 1271428689, 1271494225, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116945, 76008273, 58248017, 58313553, 0, 75983809, 75983810, 75983811,
  0, 58113105, 0, 58504785, 76330577, 0, 0, 72776641, 46888529,
  63665745, 80442961, 76004433, 58443345, 0, 1221293649, 0, 0, 1164413889,
  750286417, 1018721873, 1287157329, 58244177, 76269137, 1220310609, 0, 0, 0,
  1164417985, 750351953, 1018787409, 1287222865, 58309713
]⟩
  edges := 25
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed62 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518105727, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867138405, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867138390, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834505800, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 45489656882, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 45489656867, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489656612, 0, 0, 0, 0,
  0, 0, 0, 0, 40672371045, 45491696149, 0, 0, 0,
  0, 0, 0, 0, 0, 40672371030, 45491696150, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639738440, 45489656392,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736716821, 0, 2216916501, 0, 2842903061, 0, 0,
  0, 0, 0, 0, 0, 2268340566, 0, 2842903062, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  2842894664
]⟩, 3, [4, 5, 7, 9]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 0, 0,
  75995825, 0, 0, 0, 0, 75982258, 0, 0, 45643345,
  45708881, 732526161, 0, 0, 0, 0, 75982259, 0, 0,
  62420561, 62486097, 1000961617, 0, 0, 0, 0, 0, 0,
  0, 79197777, 79263313, 1269397073, 75982257, 75982258, 75982259, 0, 0,
  75983697, 76002657, 58242401, 75995985, 0, 0, 0, 0, 0,
  75983697, 0, 76002897, 58242641, 58308177, 0, 0, 0, 0,
  0, 76002657, 76002897, 0, 76248657, 0, 0, 0, 45643345,
  62420561, 79197777, 58242401, 58242641, 76248657, 0, 1220114001, 0, 0,
  45708881, 62486097, 79263313, 75995985, 58308177, 0, 1220114001, 0, 0,
  75995825, 732526161, 1000961617, 1269397073, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 58088625, 75984049, 0, 0,
  75996337, 58305713, 0, 0, 0, 0, 58088626, 75984050, 45905489,
  734557777, 734623313, 0, 0, 0, 0, 0, 1215716531, 75984051,
  62682705, 1002993233, 1003058769, 0, 0, 0, 0, 0, 79451763,
  0, 79459921, 1271428689, 1271494225, 0, 58088385, 58088386, 1215716291, 80434803,
  0, 58116945, 76008273, 58248017, 0, 0, 75983809, 75983810, 75983811,
  0, 58113105, 0, 58504785, 76330577, 0, 0, 0, 46888529,
  63665745, 80442961, 76004433, 58443345, 0, 1221293649, 0, 0, 0,
  750286417, 1018721873, 1287157329, 58244177, 76269137, 1220310609, 0, 0, 0,
  75996097, 750351953, 1018787409, 1287222865, 0, 0, 0, 0, 0,
  0, 58305473
]⟩
  edges := 17
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

private def group8_seed63 : CliqueBoxSeed 10 4 4 8 (by decide) where
  report := ⟨17609518040383, ⟨#[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  727867077985, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 727867151890, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 727867070035, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 727867138405, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 727867069270, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 727834632520, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  40672310625, 45489665057, 0, 0, 0, 0, 0, 0, 0,
  0, 40672384530, 45489665042, 0, 0, 0, 0, 0, 0,
  0, 0, 40672302675, 45485397587, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 45489664532, 0, 0, 0, 0,
  0, 0, 0, 0, 40672371045, 45491691829, 0, 0, 0,
  0, 0, 0, 0, 0, 40672301910, 45491696150, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 40639865160, 45489664328,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1736712501, 0, 2217173301, 2542018869, 0, 0, 0,
  0, 0, 0, 0, 0, 2267288406, 2542023190, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 2539991368
]⟩, 3, [4, 5, 7, 8]⟩
  ears := ⟨#[
  0, 0, 0, 0, 75982257, 0, 0, 55998641, 55998897,
  0, 0, 0, 0, 0, 75982258, 0, 0, 55998642,
  55998898, 0, 0, 0, 0, 0, 75982259, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 79197779, 79263315, 79337313, 75982257, 75982258, 75982259, 0, 0,
  75983699, 76002657, 41465185, 41530721, 0, 0, 0, 0, 0,
  75983699, 0, 76002899, 56014962, 75996001, 0, 0, 0, 0,
  0, 76002657, 76002899, 0, 76248659, 0, 0, 55998641, 55998642,
  0, 79197779, 41465185, 56014962, 76248659, 0, 76257121, 0, 55998897,
  55998898, 0, 79263315, 41530721, 75996001, 0, 76257121, 0, 0,
  0, 0, 0, 79337313, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 41311409, 75984049, 55999665, 895978673,
  0, 0, 0, 0, 0, 0, 1215716530, 75984050, 55999666,
  45909857, 0, 0, 0, 0, 0, 0, 62674546, 75984051,
  0, 62687073, 0, 0, 0, 0, 0, 0, 79451762,
  0, 79459923, 79464289, 79468385, 0, 41311169, 1215716290, 63657586, 80434802,
  0, 56346226, 41727329, 76330337, 0, 0, 75983809, 75983810, 75983811,
  0, 56407666, 0, 76008289, 41470817, 0, 0, 55999425, 55999426,
  0, 80442963, 41665889, 76004449, 0, 76330849, 0, 0, 895978433,
  46892897, 63670113, 80447329, 76268897, 41466977, 76269409, 0, 0, 0,
  0, 0, 0, 80451425
]⟩
  edges := 29
  validPaths := by decide +kernel
  validEars := by decide +kernel
  validBudget := by decide +kernel

def batch0 : Array (CliqueBoxSeed 10 4 4 8 (by decide)) :=
  #[group8_seed0, group8_seed1, group8_seed2, group8_seed3, group8_seed4, group8_seed5, group8_seed6, group8_seed7, group8_seed8, group8_seed9, group8_seed10, group8_seed11, group8_seed12, group8_seed13, group8_seed14, group8_seed15, group8_seed16, group8_seed17, group8_seed18, group8_seed19, group8_seed20, group8_seed21, group8_seed22, group8_seed23, group8_seed24, group8_seed25, group8_seed26, group8_seed27, group8_seed28, group8_seed29, group8_seed30, group8_seed31, group8_seed32, group8_seed33, group8_seed34, group8_seed35, group8_seed36, group8_seed37, group8_seed38, group8_seed39, group8_seed40, group8_seed41, group8_seed42, group8_seed43, group8_seed44, group8_seed45, group8_seed46, group8_seed47, group8_seed48, group8_seed49, group8_seed50, group8_seed51, group8_seed52, group8_seed53, group8_seed54, group8_seed55, group8_seed56, group8_seed57, group8_seed58, group8_seed59, group8_seed60, group8_seed61, group8_seed62, group8_seed63]

end RamseyC11.CliqueProfiles.Ear4Length5
end
