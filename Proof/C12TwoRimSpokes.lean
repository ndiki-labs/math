module
import all C12RimLabelExpansion
import all C12SpokeNormalization

/-! Christian Hissibini, private. Exact-cycle witnesses with two named
exterior vertices of a rim, optionally joined by an actual edge. -/
namespace Erdos556External.C12TwoRimSpokes

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C12RimLabelExpansion
open C12SpokeNormalization C12SkeletonProfiles
set_option autoImplicit false

def newRow {k : Nat} (B : Finset (Fin k)) (join : Bool) (i : Fin (k+1)) : Bool :=
  Fin.lastCases join (fun j=>decide (j∈B)) i

def wire {k : Nat} (A B : Finset (Fin k)) (join : Bool) (extra : List (Fin k×Fin k)) (a b : Fin (k+2)) : Bool :=
  Fin.lastCases (Fin.lastCases false (newRow B join) b)
    (fun i=>Fin.lastCases (newRow B join i) (allowed A extra i) b) a

def testWord {k : Nat} (A B : Finset (Fin k)) (join : Bool) (extra : List (Fin k×Fin k)) (w : Word (k+1)) : Bool :=
  decide (12≤w.length ∧ w.length<k) && decide (Function.Injective w.vertices) &&
    decide (∀ i,wire A B join extra (w.vertices i) (w.vertices (Erdos556.next i))=true)

theorem excludes {n k : Nat} (G : Graph n) (r : Rim G k)
    (x y : Fin n) (fx : ∀ i,r.vertices i≠x) (fy : ∀ i,r.vertices i≠y) (apart : x≠y)
    (missing : ∀ j,12≤j → j<k → ¬G.ContainsCycle j)
    (A B : Finset (Fin k)) (containsA : A⊆touches r x) (containsB : B⊆touches r y)
    (join : Bool) (realJoin : join=true → G.adj x y=true)
    (extra : List (Fin k×Fin k))
    (edges : ∀ e∈extra,G.adj (r.vertices e.1) (r.vertices e.2)=true)
    (w : Word (k+1)) (checked : testWord A B join extra w=true) : False := by
  let first := extend r.vertices x fx
  have unplaced (i : Fin (k+1)) : first i≠y := by
    induction i using Fin.lastCases with
    | last => rw [show first (Fin.last k)=x from outside_label r.vertices x fx];exact apart
    | cast i => rw [show first i.castSucc=r.vertices i from on_rim r.vertices x fx i];exact fy i
  let both := extend first y unplaced
  have tip (i : Fin (k+1)) (edge : newRow B join i=true) : G.adj (first i) y=true := by
    induction i using Fin.lastCases with
    | last =>
      rw [show first (Fin.last k)=x from outside_label r.vertices x fx]
      exact realJoin (by simpa [newRow] using edge)
    | cast i =>
      rw [show first i.castSucc=r.vertices i from on_rim r.vertices x fx i]
      exact (touches_iff r y i).mp (containsB (of_decide_eq_true (by simpa [newRow] using edge)))
  have actual (a b : Fin (k+2)) (edge : wire A B join extra a b=true) : G.adj (both a) (both b)=true := by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · simp [wire] at edge
    · rename_i j
      rw [show both (Fin.last (k+1))=y from outside_label first y unplaced,
        show both j.castSucc=first j from on_rim first y unplaced j,G.symm]
      exact tip j (by simpa [wire] using edge)
    · rename_i i
      rw [show both i.castSucc=first i from on_rim first y unplaced i,
        show both (Fin.last (k+1))=y from outside_label first y unplaced]
      exact tip i (by simpa [wire] using edge)
    rename_i i j
    rw [show both i.castSucc=first i from on_rim first y unplaced i,
      show both j.castSucc=first j from on_rim first y unplaced j]
    apply C12RimLabelExpansion.actual G r x fx A containsA extra edges i j
    simpa [wire] using edge
  obtain ⟨head,cycle⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨limits,once⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨lo,hi⟩ : 12≤w.length ∧ w.length<k := of_decide_eq_true limits
  apply missing _ lo hi
  refine ⟨both ∘ w.vertices,both.injective.comp (of_decide_eq_true once),?_⟩
  intro i j next
  rw [←show Erdos556.next i=j from Fin.ext next.symm]
  exact actual _ _ ((of_decide_eq_true cycle :
    ∀ i,wire A B join extra (w.vertices i) (w.vertices (Erdos556.next i))=true) i)

structure Rejected (k : Nat) where
  row : Finset (Fin k)
  witness : Word (k+1)

def valid {k : Nat} (A : Finset (Fin k)) (join : Bool) (rejects : List (Rejected k)) : Bool :=
  rejects.all (fun e=>testWord A e.row join [] e.witness)

def covers {k : Nat} (S : Finset (Fin k)) (cap width : Nat) (declined : List (Rejected k)) : Bool :=
  (profiles (C12ShortestRimContacts.banned 2)).all (fun B=>
    decide (B.card≤cap → (B∩S).card≤width) ||
      declined.any (fun e=>decide (e.row⊆B)))

theorem restricted {n k : Nat} (G : Graph n) (r : Rim G k)
    (missing : ∀ j,12≤j → j<k → ¬G.ContainsCycle j)
    (A S : Finset (Fin k)) (cap width : Nat) (join : Bool) (rejects : List (Rejected k))
    (replayed : valid A join rejects=true) (covered : covers S cap width rejects=true)
    (x y : Fin n) (fx : ∀ i,r.vertices i≠x) (fy : ∀ i,r.vertices i≠y) (apart : x≠y)
    (known : A⊆touches r x) (budget : (touches r y).card≤cap)
    (realJoin : join=true → G.adj x y=true) : (touches r y∩S).card≤width := by
  have placement := correct _ _ (pair_compatible G r missing y fy)
  have proof := List.all_eq_true.mp covered (touches r y) placement
  rcases Bool.or_eq_true_iff.mp proof with fit | banned
  · exact (of_decide_eq_true fit : (touches r y).card≤cap → _) budget
  obtain ⟨entry,mem,sub⟩ := List.any_eq_true.mp banned
  exact (excludes G r x y fx fy apart missing A entry.row known (of_decide_eq_true sub)
    join realJoin [] (by simp) entry.witness (List.all_eq_true.mp replayed entry mem)).elim

#print axioms restricted

end Erdos556External.C12TwoRimSpokes
