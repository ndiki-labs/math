module
import all TeamC64OldCut
import all C64CrossingPaid
import all EvenMultipleDeficitPaidCut

/-! Private Erdős #556 collaboration. The ordinary cut budget, anchored
shores, and both crossing cases are checked on the same profile. -/
namespace Erdos556External.TeamC64CutCheck

open RamseyC9 Even47Numerics
set_option autoImplicit false

def anchorCounts (q r δ t p : Nat) : Prop :=
  3≤q ∧ 1≤r ∧ r≤t ∧ 1≤p ∧ p≤r ∧ 4*(p-1)+3≤q ∧ 4*(p-1)<δ

instance (q r δ t p : Nat) : Decidable (anchorCounts q r δ t p) := by
  unfold anchorCounts
  infer_instance

def needsAnchors (q r δ t p h : Nat) : Prop :=
  anchorCounts q r δ t p ∧
  (∀ k, k≤4*(p-1) → ∀ a, δ-k≤a → 2*a≤q-k → 2*h<(q-k-1-a)*a) ∧
  (∀ i, i<p → ∀ m, m≤q → h < (t-r+i+1)*m+Nat.choose (q-m-(4*i-2)) 2) ∧
  (∀ i : Nat, 1 ≤ i → i < p → h < (δ-(4*i-2)-1)^2) ∧
  (∀ j, p≤j → j<r → 2*(h/(t-r+j+1))+j<q)

def anchorTest (q r δ t p h : Nat) : Bool :=
  decide (anchorCounts q r δ t p) &&
  ((List.range (4*(p-1)+1)).all fun k=>(List.range (q+1)).all fun a=>
    decide ((δ-k≤a ∧ 2*a≤q-k) → 2*h<(q-k-1-a)*a)) &&
  ((List.range p).all fun i=>(List.range (q+1)).all fun m=>
    decide (h < (t-r+i+1)*m+Nat.choose (q-m-(4*i-2)) 2)) &&
  ((List.range p).all fun i => decide (1 ≤ i → h < (δ-(4*i-2)-1)^2)) &&
  ((List.range r).all fun j=>decide (p≤j → 2*(h/(t-r+j+1))+j<q))

theorem anchor_sound {q r δ t p h : Nat} (ok : anchorTest q r δ t p h=true) :
    needsAnchors q r δ t p h := by
  unfold anchorTest at ok
  have ⟨upToTail,tail⟩ := Bool.and_eq_true_iff.mp ok
  have ⟨upToForcing,bridge⟩ := Bool.and_eq_true_iff.mp upToTail
  have ⟨upToClosure,force⟩ := Bool.and_eq_true_iff.mp upToForcing
  have ⟨counts,closure⟩ := Bool.and_eq_true_iff.mp upToClosure
  refine ⟨of_decide_eq_true counts,?_,?_,?_,?_⟩
  · intro k kh a lower upper
    have slice := List.all_eq_true.mp closure k (List.mem_range.mpr (by omega))
    exact of_decide_eq_true (List.all_eq_true.mp slice a (List.mem_range.mpr (by omega))) ⟨lower,upper⟩
  · intro i ip m small
    have slice := List.all_eq_true.mp force i (List.mem_range.mpr ip)
    exact of_decide_eq_true (List.all_eq_true.mp slice m (List.mem_range.mpr (by omega)))
  · intro i positive ip
    exact of_decide_eq_true (List.all_eq_true.mp bridge i (List.mem_range.mpr ip)) positive
  intro j active before
  exact of_decide_eq_true (List.all_eq_true.mp tail j (List.mem_range.mpr before)) active

def Anchored (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ p h, f b+pairs a-pairs t-(h+1)≤f s ∧ needsAnchors (a-t) (64-(a-t)) (d-t) t p h

def AtCrossing (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  s=128 ∧ 40≤d ∧ t=17 ∧ 4009≤f s ∧
    ((a=69 ∧ b=76 ∧ f a≤1974 ∧ f b≤2044) ∨
      (a=70 ∧ b=75 ∧ f a≤1981 ∧ f b≤2031))

instance (f : Nat→Nat) (s d t a b : Nat) : Decidable (AtCrossing f s d t a b) := by
  unfold AtCrossing
  infer_instance

def Paid (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  TeamC64OldCut.Paid f s d t a b ∨ Anchored f s d t a b ∨ Anchored f s d t b a ∨
    AtCrossing f s d t a b ∨ AtCrossing f s d t b a

theorem Paid.swap {f : Nat→Nat} {s d t a b : Nat} :
    Paid f s d t a b → Paid f s d t b a := by
  rintro (old|left|right|cross|reverse)
  · exact Or.inl old.swap
  · exact Or.inr (Or.inr (Or.inl left))
  · exact Or.inr (Or.inl right)
  · exact Or.inr (Or.inr (Or.inr (Or.inr cross)))
  exact Or.inr (Or.inr (Or.inr (Or.inl reverse)))

inductive Certificate where
  | old (c : TeamC64OldCut.Certificate)
  | anchor (reverse : Bool) (count budget : Nat)
  | crossing

def sideReflects (f : Nat→Nat) (s d t a b p h : Nat) : Bool :=
  decide (f b+pairs a-pairs t-(h+1)≤f s) && anchorTest (a-t) (64-(a-t)) (d-t) t p h

private theorem sideReflected {f : Nat→Nat} {s d t a b p h : Nat}
    (ok : sideReflects f s d t a b p h=true) : Anchored f s d t a b := by
  have ⟨price,proof⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨p,h,of_decide_eq_true price,anchor_sound proof⟩

def reflects (f : Nat→Nat) (s d t a b : Nat) (c : Option Certificate) : Bool :=
  match c with
  | none => TeamC64OldCut.reflects f s d t a b none
  | some (.old witness) => TeamC64OldCut.reflects f s d t a b (some witness)
  | some (.anchor false p h) => sideReflects f s d t a b p h
  | some (.anchor true p h) => sideReflects f s d t b a p h
  | some .crossing => decide (AtCrossing f s d t a b)

theorem reflected {f : Nat→Nat} {s d t a b : Nat} {c : Option Certificate}
    (ok : reflects f s d t a b c=true) : Paid f s d t a b := by
  rcases c with _|witness
  · exact Or.inl (TeamC64OldCut.sound (extra := none) ok)
  cases witness with
  | old witness => exact Or.inl (TeamC64OldCut.sound (extra := some witness) ok)
  | anchor reverse p h =>
    cases reverse
    · exact Or.inr (Or.inl (sideReflected ok))
    exact Or.inr (Or.inr (Or.inl (sideReflected ok)))
  | crossing => exact Or.inr (Or.inr (Or.inr (Or.inl (of_decide_eq_true ok))))

def AnchorEngine : Prop :=
  ∀ {n : Nat} (G : Graph n) (A S B : List (Fin n)),
    (A++S++B).Nodup →
    (∀ x∈A,∀ y∈B,¬G.Adj x y) →
    ∀ {d p h capB : Nat},
      (∀ x∈A,d≤G.degreeIn (A++S++B) x) →
      needsAnchors A.length (64-A.length) (d-S.length) S.length p h →
      G.edgeCountIn (S++B)≤capB →
      ¬ExteriorBlockReduction.ContainsExact G 64 →
      G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(h+1)

theorem anchorEngine : AnchorEngine := by
  intro n G A S B once separate d p h capB degree rules right absence
  obtain ⟨counts,closure,anchor,bridge,remaining⟩ := rules
  obtain ⟨_,positiveR,space,pop,enough,big,positive⟩ := counts
  let k := 64-A.length-1
  have kEq : k+1=64-A.length := by dsimp [k];omega
  have exactOrder : A.length+(k+1)=64 := by rw [kEq];omega
  exact EvenMultipleDeficitPaidCut.by_rank G A S B once separate (k := k) (p := p) (budget := h) degree
    (by rwa [kEq]) pop (by rwa [kEq]) big positive
    (by simpa only [kEq] using anchor)
    (by simpa only [pow_two] using bridge) closure
    (by simpa only [kEq] using remaining) right (by rwa [exactOrder])

private theorem anchored_actual {n : Nat} (engine : AnchorEngine) (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat}
    (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 64)
    (cert : Anchored f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  obtain ⟨p,h,price,witness⟩ := cert
  have cut :=
    engine G A S B once noCross
      (fun x hx=>degree x (List.mem_append_left _ (List.mem_append_left _ hx)))
      (by simpa only [List.length_append,Nat.add_sub_cancel] using witness) right avoid
  exact cut.trans price

private theorem crossing_actual {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤f (A++S).length)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (minimal : C68MinimumSeparator.Minimal G (A++S++B).toFinset S.toFinset)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 64)
    (cert : AtCrossing f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  obtain ⟨_,low,sizeS,ceiling,first|second⟩ := cert
  · obtain ⟨leftSize,rightSize,leftCap,rightCap⟩ := first
    rw [List.length_append] at leftSize rightSize
    exact (C64CrossingPaid.bound52 G A S B once (by omega) sizeS (by omega)
      (fun x hx=>low.trans (degree x hx)) noCross (left.trans leftCap)
      (right.trans rightCap) minimal avoid).trans ceiling
  obtain ⟨leftSize,rightSize,leftCap,rightCap⟩ := second
  rw [List.length_append] at leftSize rightSize
  exact (C64CrossingPaid.bound53 G A S B once (by omega) sizeS (by omega)
    (fun x hx=>low.trans (degree x hx)) noCross (left.trans leftCap)
    (right.trans rightCap) minimal avoid).trans ceiling

theorem actual {n : Nat} (engine : AnchorEngine) (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤f (A++S).length)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (minimal : C68MinimumSeparator.Minimal G (A++S++B).toFinset S.toFinset)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 64)
    (certificate : Paid f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  classical
  have swap : (B++S++A).Perm (A++S++B) := by
    have p : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have q : (B++S).Perm (S++B) := List.perm_append_comm
    simpa only [List.append_assoc] using p.trans (q.append_left A)
  have otherLeft : G.edgeCountIn (B++S)≤f (B++S).length := by
    rw [G.edgeCountIn_perm List.perm_append_comm,List.length_append,Nat.add_comm,←List.length_append]
    exact right
  have otherRight : G.edgeCountIn (S++A)≤f (S++A).length := by
    rw [G.edgeCountIn_perm List.perm_append_comm,List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have otherDegree (x : Fin n) (hx : x∈B++S++A) : d≤G.degreeIn (B++S++A) x := by
    have agree : G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x := swap.countP_eq _
    rw [agree]
    exact degree x (swap.subset hx)
  have otherNoCross : ∀ x∈B,∀ y∈A,¬G.Adj x y :=
    fun x hx y hy e=>noCross y hy x hx (G.symmetric e)
  have sameSupport : (B++S++A).toFinset=(A++S++B).toFinset := by
    ext x
    exact List.mem_toFinset.trans (swap.mem_iff.trans List.mem_toFinset.symm)
  have otherMinimal : C68MinimumSeparator.Minimal G (B++S++A).toFinset S.toFinset := by
    rw [sameSupport]
    exact minimal
  rcases certificate with old|first|second|cross|reverse
  · exact TeamC64OldCut.actual G A S B once noCross degree left right avoid old
  · exact anchored_actual engine G A S B once noCross degree right avoid first
  · have moved : Anchored f s d S.length (B++S).length (S++A).length :=
      by simpa only [List.length_append,Nat.add_comm] using second
    have result := anchored_actual engine G B S A (swap.nodup_iff.mpr once) otherNoCross otherDegree otherRight avoid moved
    rwa [G.edgeCountIn_perm swap] at result
  · exact crossing_actual G A S B once noCross degree left right minimal avoid cross
  have moved : AtCrossing f s d S.length (B++S).length (S++A).length :=
    by simpa only [List.length_append,Nat.add_comm] using reverse
  have result := crossing_actual G B S A (swap.nodup_iff.mpr once) otherNoCross otherDegree otherLeft otherRight otherMinimal avoid moved
  rwa [G.edgeCountIn_perm swap] at result

#print axioms reflected
#print axioms actual
end Erdos556External.TeamC64CutCheck
