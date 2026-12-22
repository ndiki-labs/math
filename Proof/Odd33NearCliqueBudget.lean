module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd33NearCliqueBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
universe u

private def missing (u v a b : Fin 4) : Prop :=
  (a=u ∧ b=v) ∨ (a=v ∧ b=u)
private instance  (u v a b : Fin 4) : Decidable (missing u v a b) := by unfold missing; infer_instance

private def other (u v a b : Fin 4) : Prop :=
  a≠u ∧ a≠v ∧ b≠u ∧ b≠v
private instance  (u v a b : Fin 4) : Decidable (other u v a b) := by unfold other; infer_instance

private def eligible (u v a b : Fin 4) (k : Nat) : Prop :=
  (k=1 → ¬missing u v a b) ∧ (k=3 → ¬other u v a b)

private instance  (u v a b : Fin 4) (k : Nat) : Decidable (eligible u v a b k) := by unfold eligible; infer_instance

private def Orders (k : Nat) : Prop :=
  ∀ u v a b : Fin 4,u≠v → a≠b → eligible u v a b k →
    ∃ f : Fin (k+1)→Fin 4,
      Function.Injective f ∧ f 0=a ∧ f (Fin.last k)=b ∧
        ∀ j : Fin k,¬missing u v (f j.castSucc) (f j.succ)

private theorem orders (k : Nat) (lo : 1≤k) (hi : k≤3) : Orders k := by
  intro u v a b uv ab allows
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · let f (i : Fin 2) := [a,b][i.val]
    refine ⟨f,?_,rfl,rfl,?_⟩
    · intro i j eq
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (ab eq)
      · exact False.elim (ab eq.symm)
      · rfl
    intro j
    fin_cases j
    exact allows.1 rfl
  · have choose : ∀ u v a b : Fin 4,u≠v → a≠b →
        ∃ c : Fin 4,c≠a ∧ c≠b ∧ ¬missing u v a c ∧ ¬missing u v c b := by decide +kernel
    obtain ⟨c,ca,cb,ac,ec⟩ := choose u v a b uv ab
    let f (i : Fin 3) := [a,c,b][i.val]
    refine ⟨f,?_,rfl,rfl,?_⟩
    · intro i j eq
      have options (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by omega
      rcases options i with rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl <;>
        simp_all [f,Ne.symm ab,Ne.symm ca,Ne.symm cb]
    intro j
    fin_cases j
    · exact ac
    exact ec
  have choose : ∀ u v a b : Fin 4,u≠v → a≠b → ¬other u v a b →
      ∃ c d : Fin 4,c≠a ∧ c≠b ∧ d≠a ∧ d≠b ∧ c≠d ∧
        ¬missing u v a c ∧ ¬missing u v c d ∧ ¬missing u v d b := by decide +kernel
  obtain ⟨c,d,ca,cb,da,db,cd,ac,ec,last⟩ := choose u v a b uv ab (allows.2 rfl)
  let f (i : Fin 4) := [a,c,d,b][i.val]
  refine ⟨f,?_,rfl,rfl,?_⟩
  · intro i j eq
    have options (x : Fin 4) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
    rcases options i with rfl|rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl|rfl <;>
      simp_all [f,Ne.symm ab,Ne.symm ca,Ne.symm cb,Ne.symm da,Ne.symm db,Ne.symm cd]
  intro j
  fin_cases j
  · exact ac
  · exact ec
  exact last

private abbrev Label := Fin 4×Fin 5

private def allowed (u v a b : Fin 4) (d : Nat) : Prop :=
  d=0 ∨ (a=b ∧ d≠1) ∨ (missing u v a b ∧ d≤2) ∨ (other u v a b ∧ d=4)

private instance  (u v a b : Fin 4) (d : Nat) : Decidable (allowed u v a b d) := by unfold allowed; infer_instance

private def near (u v : Fin 4) (x y : Label) : Bool :=
  decide (allowed u v x.1 y.1 ((x.2.val-y.2.val)+(y.2.val-x.2.val)))

private def labels : List Label :=
  (List.finRange 4).flatMap (fun a=>(List.finRange 5).map (fun j=>(a,j)))

private def canChoose (u v : Fin 4) : Nat→List Label→Bool
  | 0,_ => true
  | k+1,L => L.any (fun a=>canChoose u v k (L.filter (fun b=>decide (a≠b) && near u v a b)))

private theorem choose_of_list (u v : Fin 4) (D L : List Label)
    (subset : ∀ a∈D,a∈L) (all : D.Pairwise (fun a b=>a≠b ∧ near u v a b=true)) :
    canChoose u v D.length L=true := by
  induction D generalizing L with
  | nil => rfl
  | cons a rest ih =>
    unfold List.length
    unfold canChoose
    apply List.any_eq_true.mpr
    refine ⟨a,subset a (by simp),?_⟩
    have pair := List.pairwise_cons.mp all
    apply ih _ ?_ pair.2
    intro b hb
    exact List.mem_filter.mpr ⟨subset b (by simp [hb]),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (pair.1 b hb).1,(pair.1 b hb).2⟩⟩

private theorem bucket_bound (u v : Fin 4) (diff : u≠v) (D : Finset Label)
    (pair : ∀ a∈D,∀ b∈D,a≠b → near u v a b=true) : D.card≤4 := by
  by_contra! extra
  obtain ⟨F,sub,count⟩ := Finset.exists_subset_card_eq (n:=5) (s:=D) (by omega : 5≤D.card)
  have all : F.toList.Pairwise (fun a b=>a≠b ∧ near u v a b=true) :=
    (List.nodup_iff_pairwise_ne.mp F.nodup_toList).imp_of_mem
      (fun ha hb ne=>⟨ne,pair _ (sub (Finset.mem_toList.mp ha)) _ (sub (Finset.mem_toList.mp hb)) ne⟩)
  have covers (a : Label) : a∈labels := by
    apply List.mem_flatMap.mpr
    exact ⟨a.1,List.mem_finRange _,List.mem_map.mpr ⟨a.2,List.mem_finRange _,Prod.ext rfl rfl⟩⟩
  have yes := choose_of_list u v F.toList labels (fun a _=>covers a) all
  rw [Finset.length_toList,count] at yes
  have audit : ∀ u v : Fin 4,u≠v → canChoose u v 5 labels=false := by decide +kernel
  rw [audit u v diff] at yes
  contradiction

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin 4→V) (once : Function.Injective W) (outside : ∀ i j,P.vertex i≠W j)
    (u v : Fin 4) (different : u≠v)
    (haveEdges : ∀ a b,a≠b→¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))→G.Adj (W a) (W b))
    (absent : ¬Extends P) (long : 10≤p) : fourSum (fun r=>contacts P (W r))≤p+2 := by
  classical
  have compatible (i j : Fin (p+1)) (a b : Fin 4) (ordered : i.val<j.val)
      (close : j.val ≤ i.val+4) (first : G.Adj (W a) (P.vertex i)) (last : G.Adj (W b) (P.vertex j)) :
      allowed u v a b (j.val-i.val) := by
    by_cases same : a=b
    · subst b
      have notNext : j.val-i.val≠1 := fun eq=>absent
        (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P (W a)
          (fun k=>outside k a) i j (by omega) first last)
      exact Or.inr (Or.inl ⟨rfl,notNext⟩)
    by_contra no
    let k := max 1 (j.val-i.val-1)
    have klo : 1≤k := by dsimp only [k];omega
    have khi : k≤3 := by dsimp only [k];omega
    have good : eligible u v a b k := by
      constructor
      · intro one hit
        apply no
        exact Or.inr (Or.inr (Or.inl ⟨hit,by dsimp only [k] at one;omega⟩))
      intro three hit
      apply no
      exact Or.inr (Or.inr (Or.inr ⟨hit,by dsimp only [k] at three;omega⟩))
    obtain ⟨f,injective,start,finish,uses⟩ := orders k klo khi u v a b different same good
    let Q : Path G.Adj (k+1) :=
      ⟨W∘f,once.comp injective,fun t=>haveEdges _ _ (fun eq=>by
        have hits := congrArg Fin.val (injective eq)
        change t.val=t.val+1 at hits
        omega) (uses t)⟩
    apply absent
    apply bridge_detour P Q (fun i j=>outside i (f j)) i j ordered
      (by dsimp only [k];omega) (by dsimp only [k];omega)
    · change G.Adj (P.vertex i) (W (f 0))
      rw [start]
      exact first.symm
    change G.Adj (W (f (Fin.last k))) (P.vertex j)
    rwa [finish]
  let D := (Finset.univ : Finset (Fin 4×Fin (p+1))).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  let buckets := (p+5)/5
  let group (u : Fin 4×Fin (p+1)) : Fin buckets := ⟨u.2.val/5,by
    dsimp only [buckets]
    have := u.2.isLt
    omega⟩
  let inGroup (g : Fin buckets) := D.filter (fun a=>group a=g)
  let place (a : Fin 4×Fin (p+1)) : Label := ⟨a.1,⟨a.2.val%5,Nat.mod_lt _ (by decide)⟩⟩
  have fibre (g : Fin buckets) : (inGroup g).card≤4 := by
    have inside {a} (member : a∈inGroup g) : a.2.val/5=g.val :=
      congrArg Fin.val (Finset.mem_filter.mp member).2
    have hasEdge {a} (member : a∈inGroup g) : G.Adj (W a.1) (P.vertex a.2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
    have placeOnce : Set.InjOn place (↑(inGroup g) : Set (Fin 4×Fin (p+1))) := by
      intro a ha b hb eq
      have same : a.1=b.1 := congrArg (fun z : Label=>z.1) eq
      have index : a.2.val%5=b.2.val%5 := congrArg (fun x=>x.2.val) eq
      have ia := inside ha
      have ib := inside hb
      exact Prod.ext same (Fin.ext (by omega))
    have pairs (a b : Fin 4×Fin (p+1)) (ha : a∈inGroup g) (hb : b∈inGroup g) :
        near u v (place a) (place b)=true := by
      have ia := inside ha
      have ib := inside hb
      unfold near
      apply decide_eq_true
      change allowed u v a.1 b.1 ((a.2.val%5-b.2.val%5)+(b.2.val%5-a.2.val%5))
      rcases lt_trichotomy a.2.val b.2.val with earlier|same|later
      · rw [show (a.2.val%5-b.2.val%5)+(b.2.val%5-a.2.val%5)=b.2.val-a.2.val by omega]
        exact compatible a.2 b.2 a.1 b.1 earlier (by omega) (hasEdge ha) (hasEdge hb)
      · rw [same]
        exact Or.inl (by omega)
      rw [show (a.2.val%5-b.2.val%5)+(b.2.val%5-a.2.val%5)=a.2.val-b.2.val by omega]
      have rev := compatible b.2 a.2 b.1 a.1 later (by omega) (hasEdge hb) (hasEdge ha)
      simpa [allowed,missing,other,eq_comm,or_comm,or_left_comm,or_assoc,and_comm,and_left_comm,and_assoc] using rev
    have cap := bucket_bound u v different ((inGroup g).image place) (fun x hx y hy _=>by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact pairs a b ha hb)
    rwa [Finset.card_image_of_injOn placeOnce] at cap
  have count : D.card≤4*buckets := by
    have partition : D.card=∑ g : Fin buckets,(inGroup g).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [partition]
    calc
      _≤∑ _ : Fin buckets,4 := Finset.sum_le_sum (fun g _=>fibre g)
      _=4*buckets := by simp [Nat.mul_comm]
  have countExact : D.card=familyContacts P W := (Fintype.card_subtype _).symm
  rw [countExact,(fanFact% Erdos556External.TwoPathExtension.familyContacts_eq)] at count
  dsimp only [buckets] at count
  omega

#print axioms bound
end Erdos556External.Odd33NearCliqueBudget
