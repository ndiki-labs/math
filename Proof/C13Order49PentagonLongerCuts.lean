module
import all C13MixedCutOptions
import all C13PathsOnDisjointSets

/-! A cut from a pentagon to a peeled nine- or eleven-rim has the
corresponding manuscript cap. The certificate only sees adjacent
contact rows on the pentagon. -/
namespace Erdos556External.C13Order49PentagonLongerCuts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open RamseyC9 (cycleStep cycleStep_add cycleStep_period)
open C12ShortCircumference (relation)
open C13CyclicRowBound
open C13MixedRimRows7To5 (row cover)
open C13PathsOnDisjointSets
open C13RimCutContacts (count independent separate)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem incompatible {n k l : Nat} (G : Graph n) (P : Rim G 5)
    (R : Rim G k) (apart : Disjoint (Set.range P.vertices) (Set.range R.vertices))
    (size : l<5) (target : k+l+1=13) (_positive : 0<k)
    (free : ¬G.ContainsCycle 13) (i : Fin k) {a b : Fin 5}
    (first : a∈touches P (R.vertices i)) (last : b∈touches P (R.vertices (cycleStep i 1)))
    (step : cycleStep a l=b ∨ cycleStep b l=a) : False := by
  obtain ⟨A⟩ := rim G P size step
  have wrap : cycleStep (cycleStep i 1) (k-1)=i := by
    rw [cycleStep_add,show 1+(k-1)=k by omega,cycleStep_period]
  obtain ⟨B⟩ := rim G R (by omega : k-1<k) (Or.inl wrap)
  have join : (relation G).Adj (P.vertices b) (R.vertices (cycleStep i 1)) :=
    (touches_iff P _ _).mp last
  have close : (relation G).Adj (R.vertices i) (P.vertices a) :=
    (relation G).symmetric ((touches_iff P _ _).mp first)
  have length : l+1+(k-1)+1=13 := by omega
  exact free (length ▸ closes G (connect A B apart join) close)

private def weights : Fin 11→Nat := ![0,1,1,1,2,1,2,2,1,2,2]

private theorem weight_spec : ∀ i,weights i=(row i).card := by decide +kernel

private def rules (l : Nat) : Rules 11 :=
  ⟨weights,(fun i j=>decide (Disjoint (row i) (row j) ∧
    ∀ a∈row i,∀ b∈row j,¬(cycleStep a l=b ∨ cycleStep b l=a))),(fun _ _=>false)⟩

private theorem no_spent (l : Nat) (first current : Fin 11) (later : List (Fin 11)) :
    spent (rules l) first current later=0 := by
  induction later generalizing current with
  | nil => rfl
  | cons next rest ih =>
    change 0+spent (rules l) first next rest=0
    rw [ih]

private theorem nine_scores (i : Fin 11) : (scores (rules 3) i 8)[i.val][0]≤12 := by
  fin_cases i <;> decide +kernel

private theorem eleven_scores (i : Fin 11) : (scores (rules 1) i 10)[i.val][0]≤11 := by
  fin_cases i <;> decide +kernel

private theorem compatible_rows {n k l : Nat} (G : Graph n) (P : Rim G 5) (R : Rim G k)
    (apart : Disjoint (Set.range P.vertices) (Set.range R.vertices))
    (short : MissingShorterOdd G 5) (free : ¬G.ContainsCycle 13)
    (size : l<5) (target : k+l+1=13) (positive : 0<k) :
    ∃ F : Fin k→Fin 11,(∀ i,row (F i)=touches P (R.vertices i)) ∧
      ∀ i,(rules l).compatible (F i) (F (cycleStep i 1))=true := by
  have tri : ¬G.ContainsCycle 3 := short 3 (by decide) (by decide)
  have options i := cover (touches P (R.vertices i)) (independent G P (R.vertices i) tri)
  choose F actual using options
  refine ⟨F,actual,?_⟩
  intro i
  apply decide_eq_true
  rw [actual,actual]
  refine ⟨separate G R P tri i,?_⟩
  intro a ha b hb direction
  exact incompatible G P R apart size target positive free i ha hb direction

theorem nine {n : Nat} (G : Graph n) (P : Rim G 5) (R : Rim G 9)
    (apart : Disjoint (Set.range P.vertices) (Set.range R.vertices))
    (short : MissingShorterOdd G 5) (free : ¬G.ContainsCycle 13) :
    count P R≤12 := by
  obtain ⟨F,actual,near⟩ := compatible_rows G P R apart short free (l:=3) (by decide) (by decide) (by decide)
  let rest := [F 1,F 2,F 3,F 4,F 5,F 6,F 7,F 8]
  have route : allowed (rules 3) (F 0) (F 0) rest :=
    ⟨near 0,near 1,near 2,near 3,near 4,near 5,near 6,near 7,near 8⟩
  have bound := (sound (rules 3) (F 0) rest (F 0) 0 route
    (by rw [no_spent];decide)).trans (nine_scores (F 0))
  have table : (Finset.univ : Finset (Fin 9))={0,1,2,3,4,5,6,7,8} := by decide +kernel
  rw [C13RimCutContacts.symmetric, count, table]
  simpa [weight,rules,rest,weight_spec,actual,Finset.sum_insert,Nat.add_assoc] using bound

theorem eleven {n : Nat} (G : Graph n) (P : Rim G 5) (R : Rim G 11)
    (apart : Disjoint (Set.range P.vertices) (Set.range R.vertices))
    (short : MissingShorterOdd G 5) (free : ¬G.ContainsCycle 13) :
    count P R≤11 := by
  obtain ⟨F,actual,near⟩ := compatible_rows G P R apart short free (l:=1) (by decide) (by decide) (by decide)
  let rest := [F 1,F 2,F 3,F 4,F 5,F 6,F 7,F 8,F 9,F 10]
  have route : allowed (rules 1) (F 0) (F 0) rest :=
    ⟨near 0,near 1,near 2,near 3,near 4,near 5,near 6,near 7,near 8,near 9,near 10⟩
  have bound := (sound (rules 1) (F 0) rest (F 0) 0 route
    (by rw [no_spent];decide)).trans (eleven_scores (F 0))
  have table : (Finset.univ : Finset (Fin 11))={0,1,2,3,4,5,6,7,8,9,10} := by decide +kernel
  rw [C13RimCutContacts.symmetric, count, table]
  simpa [weight,rules,rest,weight_spec,actual,Finset.sum_insert,Nat.add_assoc] using bound

#print axioms nine
#print axioms eleven
end Erdos556External.C13Order49PentagonLongerCuts
