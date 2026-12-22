module
import all TeamC56OldCut
import all TeamC64CutCheck
import all EvenMultipleDeficitPaidCut

/-! Private Erdős #556 collaboration. The ordinary cut budget and anchored shores are checked on the same profile. -/
namespace Erdos556External.TeamC56CutCheck

open RamseyC9 Even47Numerics
open TeamC64CutCheck (needsAnchors anchorTest anchor_sound)
set_option autoImplicit false

def Anchored (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ p h, f b+pairs a-pairs t-(h+1)≤f s ∧ needsAnchors (a-t) (56-(a-t)) (d-t) t p h

def Paid (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  TeamC56OldCut.Paid f s d t a b ∨ Anchored f s d t a b ∨ Anchored f s d t b a

theorem Paid.swap {f : Nat→Nat} {s d t a b : Nat} :
    Paid f s d t a b → Paid f s d t b a := by
  rintro (old|left|right)
  · exact Or.inl old.swap
  · exact Or.inr (Or.inr left)
  exact Or.inr (Or.inl right)

inductive Certificate where
  | old (c : TeamC56OldCut.Certificate)
  | anchor (reverse : Bool) (count budget : Nat)

def sideReflects (f : Nat→Nat) (s d t a b p h : Nat) : Bool :=
  decide (f b+pairs a-pairs t-(h+1)≤f s) && anchorTest (a-t) (56-(a-t)) (d-t) t p h

private theorem sideReflected {f : Nat→Nat} {s d t a b p h : Nat}
    (ok : sideReflects f s d t a b p h=true) : Anchored f s d t a b := by
  have ⟨price,proof⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨p,h,of_decide_eq_true price,anchor_sound proof⟩

def reflects (f : Nat→Nat) (s d t a b : Nat) (c : Option Certificate) : Bool :=
  match c with
  | none => TeamC56OldCut.reflects f s d t a b none
  | some (.old witness) => TeamC56OldCut.reflects f s d t a b (some witness)
  | some (.anchor false p h) => sideReflects f s d t a b p h
  | some (.anchor true p h) => sideReflects f s d t b a p h

theorem reflected {f : Nat→Nat} {s d t a b : Nat} {c : Option Certificate}
    (ok : reflects f s d t a b c=true) : Paid f s d t a b := by
  rcases c with _|witness
  · exact Or.inl (TeamC56OldCut.sound (extra := none) ok)
  cases witness with
  | old witness => exact Or.inl (TeamC56OldCut.sound (extra := some witness) ok)
  | anchor reverse p h =>
    cases reverse
    · exact Or.inr (Or.inl (sideReflected ok))
    exact Or.inr (Or.inr (sideReflected ok))

def AnchorEngine : Prop :=
  ∀ {n : Nat} (G : Graph n) (A S B : List (Fin n)),
    (A++S++B).Nodup →
    (∀ x∈A,∀ y∈B,¬G.Adj x y) →
    ∀ {d p h capB : Nat},
      (∀ x∈A,d≤G.degreeIn (A++S++B) x) →
      needsAnchors A.length (56-A.length) (d-S.length) S.length p h →
      G.edgeCountIn (S++B)≤capB →
      ¬ExteriorBlockReduction.ContainsExact G 56 →
      G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(h+1)

theorem anchorEngine : AnchorEngine := by
  intro n G A S B once separate d p h capB degree rules right absence
  obtain ⟨counts,closure,anchor,bridge,remaining⟩ := rules
  obtain ⟨_,positiveR,space,pop,enough,big,positive⟩ := counts
  let k := 56-A.length-1
  have kEq : k+1=56-A.length := by dsimp [k];omega
  have exactOrder : A.length+(k+1)=56 := by rw [kEq];omega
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
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 56)
    (cert : Anchored f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  obtain ⟨p,h,price,witness⟩ := cert
  have cut :=
    engine G A S B once noCross
      (fun x hx=>degree x (List.mem_append_left _ (List.mem_append_left _ hx)))
      (by simpa only [List.length_append,Nat.add_sub_cancel] using witness) right avoid
  exact cut.trans price

theorem actual {n : Nat} (engine : AnchorEngine) (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤f (A++S).length)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 56)
    (certificate : Paid f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  classical
  have swap : (B++S++A).Perm (A++S++B) := by
    have p : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have q : (B++S).Perm (S++B) := List.perm_append_comm
    simpa only [List.append_assoc] using p.trans (q.append_left A)
  have otherRight : G.edgeCountIn (S++A)≤f (S++A).length := by
    rw [G.edgeCountIn_perm List.perm_append_comm,List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have otherDegree (x : Fin n) (hx : x∈B++S++A) : d≤G.degreeIn (B++S++A) x := by
    have agree : G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x := swap.countP_eq _
    rw [agree]
    exact degree x (swap.subset hx)
  have otherNoCross : ∀ x∈B,∀ y∈A,¬G.Adj x y :=
    fun x hx y hy e=>noCross y hy x hx (G.symmetric e)
  rcases certificate with old|first|second
  · exact TeamC56OldCut.actual G A S B once noCross degree left right avoid old
  · exact anchored_actual engine G A S B once noCross degree right avoid first
  · have moved : Anchored f s d S.length (B++S).length (S++A).length :=
      by simpa only [List.length_append,Nat.add_comm] using second
    have result := anchored_actual engine G B S A (swap.nodup_iff.mpr once) otherNoCross otherDegree otherRight avoid moved
    rwa [G.edgeCountIn_perm swap] at result

#print axioms reflected
#print axioms actual
end Erdos556External.TeamC56CutCheck
