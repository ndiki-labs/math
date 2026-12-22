module
import all C48SplitCutNumbers
import all C46ClosureNumbers
import all TeamC32SplicedPaid
import all TeamC32OldCut
import all TeamC64CutCheck
import all EvenMultipleDeficitPaidCut

namespace Erdos556External.TeamC32CutCheck

open RamseyC9 Even47Numerics
open TeamC64CutCheck (needsAnchors anchorTest anchor_sound)
set_option autoImplicit false

def Anchored (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ p h, f b+pairs a-pairs t-(h+1)≤f s ∧ needsAnchors (a-t) (32-(a-t)) (d-t) t p h

def Split (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ h plans, f b+pairs a-pairs t-(h+1)≤f s ∧ C48SplitCutNumbers.Valid (a-t) (32-(a-t)) t (d-t) h plans

def Local (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ h, f b+pairs a-pairs t-(h+1)≤f s ∧ C46ClosureNumbers.Numeric 32 (a-t) (32-(a-t)) t d h

def Spliced (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  ∃ r k h, f b+pairs a-pairs t-(h+1)≤f s ∧
    pairs a+f (b-t)+(t-r)*(b-t)+C32SpliceFans.allowance k r (b-t)≤f s ∧
    TeamC32SplicedPaid.Numeric (a-t) r k t d h

def Side (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  Anchored f s d t a b ∨ Split f s d t a b ∨ Local f s d t a b ∨ Spliced f s d t a b

def Paid (f : Nat→Nat) (s d t a b : Nat) : Prop :=
  TeamC32OldCut.Paid f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

theorem Paid.swap {f : Nat→Nat} {s d t a b : Nat} :
    Paid f s d t a b → Paid f s d t b a := by
  rintro (old|first|second)
  · exact Or.inl old.swap
  · exact Or.inr (Or.inr first)
  exact Or.inr (Or.inl second)

inductive Certificate where
  | old (c : TeamC32OldCut.Certificate)
  | anchor (reverse : Bool) (count budget : Nat)
  | split (reverse : Bool) (budget : Nat) (plans : List Nat)
  | «local» (reverse : Bool) (budget : Nat)
  | spliced (reverse : Bool) (retained inserts budget : Nat)

private inductive SideCertificate where
  | anchor (count budget : Nat)
  | split (budget : Nat) (plans : List Nat)
  | «local» (budget : Nat)
  | spliced (retained inserts budget : Nat)

private def sideReflects (f : Nat→Nat) (s d t a b : Nat) : SideCertificate → Bool
  | .anchor p h =>
    decide (f b+pairs a-pairs t-(h+1)≤f s) && anchorTest (a-t) (32-(a-t)) (d-t) t p h
  | .split h plans =>
    decide (f b+pairs a-pairs t-(h+1)≤f s ∧ C48SplitCutNumbers.Valid (a-t) (32-(a-t)) t (d-t) h plans)
  | .«local» h =>
    decide (f b+pairs a-pairs t-(h+1)≤f s ∧ C46ClosureNumbers.Numeric 32 (a-t) (32-(a-t)) t d h)
  | .spliced r k h =>
    decide (f b+pairs a-pairs t-(h+1)≤f s ∧
      pairs a+f (b-t)+(t-r)*(b-t)+C32SpliceFans.allowance k r (b-t)≤f s ∧
      TeamC32SplicedPaid.Numeric (a-t) r k t d h)

private theorem sideReflected {f : Nat→Nat} {s d t a b : Nat} {c : SideCertificate}
    (ok : sideReflects f s d t a b c=true) : Side f s d t a b := by
  cases c with
  | anchor p h =>
    have ⟨price,proof⟩ := Bool.and_eq_true_iff.mp ok
    exact Or.inl ⟨p,h,of_decide_eq_true price,anchor_sound proof⟩
  | split h plans =>
    have ⟨price,proof⟩ := of_decide_eq_true ok
    exact Or.inr (Or.inl ⟨h,plans,price,proof⟩)
  | «local» h =>
    have ⟨price,proof⟩ := of_decide_eq_true ok
    exact Or.inr (Or.inr (Or.inl ⟨h,price,proof⟩))
  | spliced r k h =>
    have ⟨price,rawPrice,proof⟩ := of_decide_eq_true ok
    exact Or.inr (Or.inr (Or.inr ⟨r,k,h,price,rawPrice,proof⟩))

private def reflectDirection (f : Nat→Nat) (s d t a b : Nat) (reverse : Bool)
    (c : SideCertificate) : Bool :=
  if reverse then sideReflects f s d t b a c else sideReflects f s d t a b c

private theorem reflectedDirection {f : Nat→Nat} {s d t a b : Nat} {reverse : Bool}
    {c : SideCertificate} (ok : reflectDirection f s d t a b reverse c=true) : Paid f s d t a b := by
  cases reverse
  · exact Or.inr (Or.inl (sideReflected ok))
  exact Or.inr (Or.inr (sideReflected ok))

def reflects (f : Nat→Nat) (s d t a b : Nat) (c : Option Certificate) : Bool :=
  match c with
  | none => TeamC32OldCut.reflects f s d t a b none
  | some (.old witness) => TeamC32OldCut.reflects f s d t a b (some witness)
  | some (.anchor reverse p h) => reflectDirection f s d t a b reverse (.anchor p h)
  | some (.split reverse h plans) => reflectDirection f s d t a b reverse (.split h plans)
  | some (.«local» reverse h) => reflectDirection f s d t a b reverse (.«local» h)
  | some (.spliced reverse r k h) => reflectDirection f s d t a b reverse (.spliced r k h)

theorem reflected {f : Nat→Nat} {s d t a b : Nat} {c : Option Certificate}
    (ok : reflects f s d t a b c=true) : Paid f s d t a b := by
  rcases c with _|witness
  · exact Or.inl (TeamC32OldCut.sound (extra := none) ok)
  cases witness with
  | old witness => exact Or.inl (TeamC32OldCut.sound (extra := some witness) ok)
  | anchor reverse p h => exact reflectedDirection (reverse:=reverse) (c:=.anchor p h) ok
  | split reverse h plans => exact reflectedDirection (reverse:=reverse) (c:=.split h plans) ok
  | «local» reverse h => exact reflectedDirection (reverse:=reverse) (c:=.«local» h) ok
  | spliced reverse r k h => exact reflectedDirection (reverse:=reverse) (c:=.spliced r k h) ok

def AnchorEngine : Prop :=
  ∀ {n : Nat} (G : Graph n) (A S B : List (Fin n)),
    (A++S++B).Nodup →
    (∀ x∈A,∀ y∈B,¬G.Adj x y) →
    ∀ {d p h capB : Nat},
      (∀ x∈A,d≤G.degreeIn (A++S++B) x) →
      needsAnchors A.length (32-A.length) (d-S.length) S.length p h →
      G.edgeCountIn (S++B)≤capB →
      ¬ExteriorBlockReduction.ContainsExact G 32 →
      G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(h+1)

theorem anchorEngine : AnchorEngine := by
  intro n G A S B once separate d p h capB degree rules right absence
  obtain ⟨counts,closure,anchor,bridge,remaining⟩ := rules
  obtain ⟨_,positiveR,space,pop,enough,big,positive⟩ := counts
  let k := 32-A.length-1
  have kEq : k+1=32-A.length := by dsimp [k];omega
  have exactOrder : A.length+(k+1)=32 := by rw [kEq];omega
  exact EvenMultipleDeficitPaidCut.by_rank G A S B once separate (k := k) (p := p) (budget := h) degree
    (by rwa [kEq]) pop (by rwa [kEq]) big positive
    (by simpa only [kEq] using anchor)
    (by simpa only [pow_two] using bridge) closure
    (by simpa only [kEq] using remaining) right (by rwa [exactOrder])

def SplitEngine : Prop :=
  ∀ {n : Nat} (G : Graph n) (A S B : List (Fin n)),
    (A++S++B).Nodup →
    (∀ x∈A,∀ y∈B,¬G.Adj x y) →
    ∀ {d h capB : Nat} {plans : List Nat},
      (∀ x∈A,d≤G.degreeIn (A++S++B) x) →
      C48SplitCutNumbers.Valid A.length (32-A.length) S.length (d-S.length) h plans →
      G.edgeCountIn (S++B)≤capB →
      ¬ExteriorBlockReduction.ContainsExact G 32 →
      G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(h+1)

def LocalEngine : Prop :=
  ∀ {n : Nat} (G : Graph n) (A S B : List (Fin n)),
    (A++S++B).Nodup →
    (∀ x∈A,∀ y∈B,¬G.Adj x y) →
    ∀ {d h capB : Nat},
      (∀ x∈A,d≤G.degreeIn (A++S++B) x) →
      C46ClosureNumbers.Numeric 32 A.length (32-A.length) S.length d h →
      G.edgeCountIn (S++B)≤capB →
      ¬ExteriorBlockReduction.ContainsExact G 32 →
      G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(h+1)

private theorem side_actual {n : Nat} (anchor : AnchorEngine) (split : SplitEngine)
    (close : LocalEngine) (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat}
    (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (rawRight : G.edgeCountIn B≤f B.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 32)
    (cert : Side f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  have minimum (x : Fin n) (hx : x∈A) : d≤G.degreeIn (A++S++B) x :=
    degree x (List.mem_append_left _ (List.mem_append_left _ hx))
  rcases cert with ⟨p,h,price,witness⟩|⟨h,plans,price,witness⟩|⟨h,price,witness⟩|⟨r,k,h,price,rawPrice,witness⟩
  · exact (anchor G A S B once noCross minimum
      (by simpa only [List.length_append,Nat.add_sub_cancel] using witness) right avoid).trans price
  · exact (split G A S B once noCross minimum
      (by simpa only [List.length_append,Nat.add_sub_cancel] using witness) right avoid).trans price
  · exact (close G A S B once noCross minimum
      (by simpa only [List.length_append,Nat.add_sub_cancel] using witness) right avoid).trans price
  exact TeamC32SplicedPaid.bound G A S B once noCross minimum
    (by simpa only [List.length_append,Nat.add_sub_cancel] using witness)
    right rawRight price (by simpa only [List.length_append,Nat.add_sub_cancel_left] using rawPrice) avoid

theorem actual {n : Nat} (anchor : AnchorEngine) (split : SplitEngine)
    (close : LocalEngine) (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat→Nat} {s d : Nat} (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (left : G.edgeCountIn (A++S)≤f (A++S).length)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (rawA : G.edgeCountIn A≤f A.length) (rawB : G.edgeCountIn B≤f B.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 32)
    (certificate : Paid f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  classical
  rcases certificate with old|first|second
  · exact TeamC32OldCut.actual G A S B once noCross degree left right avoid old
  · exact side_actual anchor split close G A S B once noCross degree right rawB avoid first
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
  have moved : Side f s d S.length (B++S).length (S++A).length :=
    by simpa only [List.length_append,Nat.add_comm] using second
  have result := side_actual anchor split close G B S A (swap.nodup_iff.mpr once)
    otherNoCross otherDegree otherRight rawA avoid moved
  rwa [G.edgeCountIn_perm swap] at result

#print axioms reflected
#print axioms actual
end Erdos556External.TeamC32CutCheck
