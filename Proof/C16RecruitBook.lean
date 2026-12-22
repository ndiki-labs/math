module
import all C16FourCharges
import all C16FourCross
import all C32SparseFanScore
import all CroppedUnorderedGapBudget
import all Odd35LocalRoute
import all Odd35FourLift

namespace Erdos556External.C16FourLineCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem without_one {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j : Fin 5) (different : i≠j) (missing : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)≤3 := by
  classical
  let N : Finset (Fin 5) := Finset.univ.filter (fun k=>G.Adj (Q.vertex i) (Q.vertex k))
  have cap : N⊆Finset.univ \ ({i,j} : Finset (Fin 5)) := by
    intro k member
    have e := (Finset.mem_filter.mp member).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro mem
    rcases Finset.mem_insert.mp mem with rfl|eq
    · exact G.irrefl e
    have same := Finset.mem_singleton.mp eq
    subst k
    exact missing e
  have bound := Finset.card_le_card cap
  have cardN : N.card=contacts Q (Q.vertex i) := by
    exact (Fintype.card_of_subtype N (fun k=>Finset.mem_filter.trans (by simp))).symm
  rw [cardN,Finset.card_sdiff_of_subset (Finset.subset_univ _)] at bound
  simpa [different] using bound

private theorem chord_clip {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (z : Exterior P Q apart) (i j : Fin 5)
    (left : G.Adj (Q.vertex i) z.val.val) (right : G.Adj (Q.vertex j) z.val.val)
    (chords : (i=0 ∧ j=2 ∧ G.Adj (Q.vertex 1) (Q.vertex 3)) ∨
      (i=2 ∧ j=4 ∧ G.Adj (Q.vertex 1) (Q.vertex 3)) ∨
      (i=1 ∧ j=3 ∧ G.Adj (Q.vertex 0) (Q.vertex 2)) ∨
      (i=1 ∧ j=3 ∧ G.Adj (Q.vertex 2) (Q.vertex 4)) ∨
      (i=0 ∧ j=3 ∧ G.Adj (Q.vertex 1) (Q.vertex 4)) ∨
      (i=1 ∧ j=4 ∧ G.Adj (Q.vertex 0) (Q.vertex 3))) : OutsideExtension P Q := by
  let label (a : Option (Fin 5)) := a.elim z.val.val Q.vertex
  have once : Function.Injective label := by
    intro a b equal
    cases a <;> cases b
    · rfl
    · exact (z.property _ (Subtype.ext equal.symm)).elim
    · exact (z.property _ (Subtype.ext equal)).elim
    exact congrArg some (Q.injective equal)
  have safe (a : Fin (p+1)) (b : Option (Fin 5)) : P.vertex a≠label b := by
    cases b
    · exact z.val.property a
    exact apart a _
  let edge := fun x y => G.Adj (label x) (label y)
  rcases chords with ⟨rfl,rfl,chord⟩|⟨rfl,rfl,chord⟩|⟨rfl,rfl,chord⟩|⟨rfl,rfl,chord⟩|⟨rfl,rfl,chord⟩|⟨rfl,rfl,chord⟩
  · refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,none,some 2,some 1,some 3,some 4] edge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro s
    change Fin 5 at s
    fin_cases s
    · exact left
    · exact right.symm
    · exact (Q.step 1).symm
    · exact chord
    · exact Q.step 3
  · refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 1,some 3,some 2,none,some 4] edge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro s
    change Fin 5 at s
    fin_cases s
    · exact Q.step 0
    · exact chord
    · exact (Q.step 2).symm
    · exact left
    · exact right.symm
  · refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 2,some 1,none,some 3,some 4] edge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro s
    change Fin 5 at s
    fin_cases s
    · exact chord
    · exact (Q.step 1).symm
    · exact left
    · exact right.symm
    · exact Q.step 3
  · refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 1,none,some 3,some 2,some 4] edge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro s
    change Fin 5 at s
    fin_cases s
    · exact Q.step 0
    · exact left
    · exact right.symm
    · exact (Q.step 2).symm
    · exact chord
  · refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,none,some 3,some 2,some 1,some 4] edge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro s
    change Fin 5 at s
    fin_cases s
    · exact left
    · exact right.symm
    · exact (Q.step 2).symm
    · exact (Q.step 1).symm
    · exact chord
  · refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 3,some 2,some 1,none,some 4] edge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro s
    change Fin 5 at s
    fin_cases s
    · exact chord
    · exact (Q.step 2).symm
    · exact (Q.step 1).symm
    · exact left
    · exact right.symm

private def keep (a b c d e : Bool) (z : Fin 5×Fin 5) : Bool :=
  decide (z.1.val+1<z.2.val ∧ ¬((z.1=0 ∧ z.2=2 ∧ c=true) ∨
    (z.1=2 ∧ z.2=4 ∧ c=true) ∨
    (z.1=1 ∧ z.2=3 ∧ a=true) ∨
    (z.1=1 ∧ z.2=3 ∧ e=true) ∨
    (z.1=0 ∧ z.2=3 ∧ d=true) ∨
    (z.1=1 ∧ z.2=4 ∧ b=true)))

private def cap (x y : Bool) := if x && y then 4 else 3

private theorem score : ∀ a b c d e : Bool,
    cap a b + (cap c d + (cap a e + (cap b c + cap d e))) +
      Fintype.card {z : Fin 5×Fin 5 // z.1<z.2 ∧ keep a b c d e z=true} ≤21 := by
  decide +kernel

private theorem row_bound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j k : Fin 5) (ij : i≠j) (ik : i≠k)
    (x y : Bool) (edge1 : x=true ↔ G.Adj (Q.vertex i) (Q.vertex j))
    (edge2 : y=true ↔ G.Adj (Q.vertex i) (Q.vertex k)) :
    contacts Q (Q.vertex i)≤cap x y := by
  by_cases a : x=true
  · by_cases b : y=true
    · rw [a,b]
      exact contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
    have h : y=false := by simp_all
    rw [a,h]
    exact without_one G Q i k ik (fun e=>b (edge2.mpr e))
  have h : x=false := by simp_all
  rw [h]
  exact without_one G Q i j ij (fun e=>a (edge1.mpr e))

private theorem without_two {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j k : Fin 5) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (first : ¬G.Adj (Q.vertex i) (Q.vertex j)) (second : ¬G.Adj (Q.vertex i) (Q.vertex k)) :
    contacts Q (Q.vertex i)≤2 := by
  classical
  let N : Finset (Fin 5) := Finset.univ.filter (fun t=>G.Adj (Q.vertex i) (Q.vertex t))
  have cap : N⊆Finset.univ \ ({i,j,k} : Finset (Fin 5)) := by
    intro t member
    have h := (Finset.mem_filter.mp member).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact G.irrefl h
    · exact first h
    exact second h
  have bound := Finset.card_le_card cap
  have cardN : N.card=contacts Q (Q.vertex i) := by
    exact (Fintype.card_of_subtype N (fun t=>Finset.mem_filter.trans (by simp))).symm
  rw [cardN,Finset.card_sdiff_of_subset (Finset.subset_univ _)] at bound
  simpa [ij,ik,jk] using bound

private theorem stronger {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j k t : Fin 5) (ij : i≠j) (ik : i≠k) (it : i≠t) (jt : j≠t) (kt : k≠t)
    (x y : Bool) (edge1 : x=true ↔ G.Adj (Q.vertex i) (Q.vertex j))
    (edge2 : y=true ↔ G.Adj (Q.vertex i) (Q.vertex k))
    (off : ¬G.Adj (Q.vertex i) (Q.vertex t)) :
    contacts Q (Q.vertex i)+1≤cap x y := by
  by_cases a : x=true
  · by_cases b : y=true
    · rw [a,b]
      exact Nat.add_le_add_right (without_one G Q i t it off) 1
    have h : y=false := by simp_all
    rw [a,h]
    exact Nat.add_le_add_right (without_two G Q i k t ik it kt (fun e=>b (edge2.mpr e)) off) 1
  have h : x=false := by simp_all
  rw [h]
  exact Nat.add_le_add_right (without_two G Q i j t ij it jt (fun e=>a (edge1.mpr e)) off) 1

def exactCap (x y : Bool) := 2+x.toNat+y.toNat

private theorem exactBound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 5)
    (i j k : Fin 5) (ij : i≠j) (ik : i≠k)
    (x y : Bool) (edge1 : x=true ↔ G.Adj (Q.vertex i) (Q.vertex j))
    (edge2 : y=true ↔ G.Adj (Q.vertex i) (Q.vertex k)) (jk : j≠k) :
    contacts Q (Q.vertex i)≤exactCap x y := by
  have ordinary := row_bound G Q i j k ij ik x y edge1 edge2
  cases x <;> cases y
  · exact without_two G Q i j k ij ik jk (fun e=>Bool.noConfusion (edge1.mpr e)) (fun e=>Bool.noConfusion (edge2.mpr e))
  · exact ordinary
  · exact ordinary
  exact ordinary

private theorem excess : ∀ a b c d e : Bool,
    20≤exactCap a b + (exactCap c d + (exactCap a e + (exactCap b c + exactCap d e))) +
      Fintype.card {z : Fin 5×Fin 5 // z.1<z.2 ∧ keep a b c d e z=true} →
    a=true ∧ e=true ∧ (b=true ∨ d=true) := by
  decide +kernel

private theorem countRest {Z : Type u} [Fintype Z]
    (line : Fin 5→Z→Prop) (keep : Fin 5×Fin 5→Bool)
    (permitted : ∀ i j : Fin 5,i<j → ∀ z,line i z → line j z → keep (i,j)=true)
    (noRepeat : ∀ (i j : Fin 5), i<j → ∀ z w : Z,
      line i z → line j z → line i w → line j w → z=w) :
    (∑ i : Fin 5,Fintype.card {z : Z // line i z})+Fintype.card {z : Z // ¬∃ i,line i z}≤Fintype.card Z+
      Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ keep a=true} := by
  classical
  let H := {z : Z // ∃ i,line i z}
  let sub (i : Fin 5) (z : H) := line i z.val
  have outer := C32SparseFanScore.score (by decide) sub keep
    (fun i j lt z=>permitted i j lt z.val)
    (fun i j lt z w a b c d=>Subtype.ext (noRepeat i j lt z.val w.val a b c d))
  have count (i : Fin 5) : Fintype.card {z : H // sub i z}=Fintype.card {z : Z // line i z} := by
    exact Fintype.card_congr ⟨fun z=>⟨z.val.val,z.property⟩,fun z=>⟨⟨z.val,i,z.property⟩,z.property⟩,
      fun _=>rfl,fun _=>rfl⟩
  simp only [count] at outer
  let parts : Z ≃ H ⊕ {z : Z // ¬∃ i,line i z} :=
    ⟨fun z=>if h : ∃ i,line i z then .inl ⟨z,h⟩ else .inr ⟨z,h⟩,
     Sum.elim Subtype.val Subtype.val,by intro z;dsimp only;split <;> rfl,by
       rintro (h|h)
       · change (if e : ∃ i,line i h.val then Sum.inl ⟨h.val,e⟩ else Sum.inr ⟨h.val,e⟩)=(Sum.inl h : H ⊕ {z : Z // ¬∃ i,line i z})
         rw [dite_eq_left h.property]
       change (if e : ∃ i,line i h.val then Sum.inl ⟨h.val,e⟩ else Sum.inr ⟨h.val,e⟩)=(Sum.inr h : H ⊕ {z : Z // ¬∃ i,line i z})
       rw [dite_eq_right h.property]⟩
  have whole := Fintype.card_congr parts
  rw [Fintype.card_sum] at whole
  omega

set_option maxHeartbeats 5000000 in
theorem impossible {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (stock : 15≤δ+surplus)
    (long : 10≤p) (roof : p≤13) (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P)
    (detour : ¬OutsideExtension P Q)
    (start finish : Fin (p+1)) (gap : start.val+7=finish.val ∨ (p=13 ∧ start.val+8=finish.val))
    (degreeFloor : 11≤δ) (linksFloor : 8≤links) (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (small : p=13 → start.val+7=finish.val → 16≤δ+surplus)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish))
    (noRepeat : ∀ i j : Fin 5,i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) :
    False := by
  classical
  let q := 4
  let Z := Exterior P Q apart
  let u (i : Fin (q+1)) := contacts P (Q.vertex i)
  let v (i : Fin (q+1)) := contacts Q (Q.vertex i)
  let line (i : Fin 5) (z : Z) := G.Adj (Q.vertex i) z.val.val
  let deg (i : Fin 5) := Fintype.card {z : Z // line i z}
  let broad (ij : Fin 5×Fin 5) := decide (ij.1.val + 1 < ij.2.val)
  have wide (i j : Fin 5) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
      broad (i,j)=true := by
    change decide (i.val + 1 < j.val)=true
    apply decide_eq_true
    by_contra! adjacent
    change i.val < j.val at before
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
        (liftOutside P Q apart) z.val z.property i j (by omega) first.symm second.symm)
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have onP := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ same=>same)
  change (∑ i : Fin 5,u i)+(p+q+1)/6≤p+q+1 at onP
  have saving : 2≤(p+q+1)/6 := by dsimp [q];omega
  have onQ : (∑ i : Fin 5,v i)≤5*q := by
    have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i)
    simpa [q,v] using total
  have one (i : Fin 5) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  let a := decide (G.Adj (Q.vertex 0) (Q.vertex 2))
  let b := decide (G.Adj (Q.vertex 0) (Q.vertex 3))
  let c := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
  let d := decide (G.Adj (Q.vertex 1) (Q.vertex 4))
  let e := decide (G.Adj (Q.vertex 2) (Q.vertex 4))
  have tight (x y : Fin 5) (before : x<y) (z : Z) (first : line x z) (second : line y z) :
      keep a b c d e (x,y)=true := by
    have gap : x.val+1<y.val := of_decide_eq_true (wide x y before z first second)
    unfold keep
    apply decide_eq_true
    refine ⟨gap,?_⟩
    intro bad
    apply detour
    apply chord_clip G P Q apart z x y first second
    simpa only [a,b,c,d,e,decide_eq_true_eq] using bad
  have outer := countRest line (keep a b c d e) tight noRepeat
  have card := score a b c d e
  let D : Set Z := {z|¬∃ i,line i z}
  change (∑ i,deg i)+Fintype.card ↥D≤Fintype.card Z+Fintype.card {z : Fin 5×Fin 5 // z.1<z.2 ∧ keep a b c d e z=true} at outer
  have row0 : v 0≤cap a b := row_bound G Q 0 2 3 (by decide) (by decide) a b (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq)
  have row1 : v 1≤cap c d := row_bound G Q 1 3 4 (by decide) (by decide) c d (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq)
  have row2 : v 2≤cap a e := row_bound G Q 2 0 4 (by decide) (by decide) a e ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) (Iff.of_eq decide_eq_true_eq)
  have row3 : v 3≤cap b c := row_bound G Q 3 0 1 (by decide) (by decide) b c ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _))
  have row4 : v 4≤cap d e := row_bound G Q 4 1 2 (by decide) (by decide) d e ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _))
  have five : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide +kernel
  have bounds : (∑ i : Fin 5,v i)≤cap a b+(cap c d+(cap a e+(cap b c+cap d e))) := by
    rw [five,Finset.sum_insert (by decide : (0 : Fin 5)∉({1,2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5)∉({2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5)∉({3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5)∉({4} : Finset (Fin 5))),Finset.sum_singleton]
    omega
  by_cases link : G.Adj (Q.vertex 0) (Q.vertex 4)
  · have paid := C16FourCycleBound.score G P Q apart standard long roof start finish gap enter leave link
    change (∑ i : Fin 5,u i)≤C16FourCycleBound.cap p start.val (finish.val-start.val) at paid
    unfold C16FourCycleBound.cap at paid
    have cover : p=13 ∧ start.val+7=finish.val → 16≤δ+surplus := fun h=>small h.1 h.2
    dsimp [q] at *
    have thin : (p=10 ∧ start.val≤3) ∨ (p=13 ∧ (start.val=0 ∨ start.val=6)) := by
      split_ifs at paid <;> omega
    have sep : start.val+7=finish.val := by split_ifs at paid <;> omega
    have few : Fintype.card ↥D≤1 := by split_ifs at paid <;> omega
    have high : 20≤(∑ i : Fin 5,v i)+Fintype.card {z : Fin 5×Fin 5 // z.1<z.2 ∧ keep a b c d e z=true} := by
      split_ifs at paid <;> omega
    have row0 : v 0≤exactCap a b := exactBound G Q 0 2 3 (by decide) (by decide) a b (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq) (by decide)
    have row1 : v 1≤exactCap c d := exactBound G Q 1 3 4 (by decide) (by decide) c d (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq) (by decide)
    have row2 : v 2≤exactCap a e := exactBound G Q 2 0 4 (by decide) (by decide) a e ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) (Iff.of_eq decide_eq_true_eq) (by decide)
    have row3 : v 3≤exactCap b c := exactBound G Q 3 0 1 (by decide) (by decide) b c ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) (by decide)
    have row4 : v 4≤exactCap d e := exactBound G Q 4 1 2 (by decide) (by decide) d e ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) (by decide)
    have bounds : (∑ i : Fin 5,v i)≤exactCap a b+(exactCap c d+(exactCap a e+(exactCap b c+exactCap d e))) := by
      rw [five,Finset.sum_insert (by decide : (0 : Fin 5)∉({1,2,3,4} : Finset (Fin 5))),
        Finset.sum_insert (by decide : (1 : Fin 5)∉({2,3,4} : Finset (Fin 5))),
        Finset.sum_insert (by decide : (2 : Fin 5)∉({3,4} : Finset (Fin 5))),
        Finset.sum_insert (by decide : (3 : Fin 5)∉({4} : Finset (Fin 5))),Finset.sum_singleton]
      omega
    obtain ⟨first,last,middle⟩ := excess a b c d e (by omega)
    have e02 : G.Adj (Q.vertex 0) (Q.vertex 2) := of_decide_eq_true first
    have e24 : G.Adj (Q.vertex 2) (Q.vertex 4) := of_decide_eq_true last
    have covered (z : Z) (h : z∉D) : ∃ s,line s z := Classical.byContradiction h
    have outside (r : Fin 5) (z : Z) (adj : line r z) : z∉D := fun h=>h ⟨r,adj⟩
    rcases middle with yes|yes
    · exact C16FourCross.exclude G P Q apart standard detour 1 (.inl ⟨rfl,of_decide_eq_true yes⟩)
        e02 e24 link minimum degreeFloor linksFloor connected start finish sep thin enter leave D few (outside 1) covered
    exact C16FourCross.exclude G P Q apart standard detour 3 (.inr ⟨rfl,of_decide_eq_true yes⟩)
      e02 e24 link minimum degreeFloor linksFloor connected start finish sep thin enter leave D few (outside 3) covered
  have row0' : v 0+1≤cap a b := stronger G Q 0 2 3 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) a b (Iff.of_eq decide_eq_true_eq) (Iff.of_eq decide_eq_true_eq) link
  have row4' : v 4+1≤cap d e := stronger G Q 4 1 2 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) d e ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _))
    ((Iff.of_eq decide_eq_true_eq).trans (G.adj_comm _ _)) (fun h=>link h.symm)
  have better : (∑ i : Fin 5,v i)+2≤cap a b+(cap c d+(cap a e+(cap b c+cap d e))) := by
    rw [five,Finset.sum_insert (by decide : (0 : Fin 5)∉({1,2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5)∉({2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5)∉({3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5)∉({4} : Finset (Fin 5))),Finset.sum_singleton]
    omega
  have paid := C16FourLineBound.score G P Q apart standard long roof start finish gap enter leave
  change (∑ i : Fin 5,u i)≤C16FourLineBound.cap p start.val (finish.val-start.val) at paid
  unfold C16FourLineBound.cap at paid
  dsimp [q] at *
  split at paid
  · rename_i h
    have full := small h.1 (by omega)
    omega
  omega

#print axioms impossible
end Erdos556External.C16FourLineCharge


namespace Erdos556External.C16FourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence Odd35FourLift
open scoped Classical
set_option autoImplicit false
universe u

def Shared {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (i j : Fin 5) (b c : Exterior P Q apart) : Prop :=
  b≠c ∧ G.Adj (Q.vertex i) b.val.val ∧ G.Adj (Q.vertex j) b.val.val ∧
    G.Adj (Q.vertex i) c.val.val ∧ G.Adj (Q.vertex j) c.val.val

theorem recruit {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (stock : 15≤δ+surplus)
    (long : 10≤p) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (start finish : Fin (p+1)) (gap : start.val+7=finish.val ∨ (p=13 ∧ start.val+8=finish.val))
    (degreeFloor : 11≤δ) (linksFloor : 8≤links) (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (small : p=13 → start.val+7=finish.val → 16≤δ+surplus)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish))
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin 5,i.val+1<j.val ∧ ∃ b c : Exterior P Q apart,Shared i j b c := by
  classical
  by_contra absent
  apply C16FourLineCharge.impossible G minimum margin stock long roof P Q apart standard detour start finish gap degreeFloor linksFloor connected small enter leave
  intro i j ordered b c bi bj ci cj
  change i.val<j.val at ordered
  by_contra different
  by_cases gap : i.val+1<j.val
  · exact absent ⟨i,j,gap,b,c,different,bi,bj,ci,cj⟩
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
    (liftOutside P Q apart) b.val b.property i j (by omega) bi.symm bj.symm)

#print axioms recruit
end Erdos556External.C16FourRecruit
