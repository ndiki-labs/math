module
import all Erdos556External.NucleusWitnessTypes

/-! Private #556, Christian Hissibini. Recruit actual contact types after
discarding at most one exceptional witness. No supplied type partition.
Support for the actual nucleus return, pending a consuming replay/admission.
-/
namespace Erdos556External.NucleusTypedReserve
open RamseyC9 CompleteCutPaths NucleusBranchingWitnesses NucleusWitnessTypes
set_option autoImplicit false

theorem recruit_after_one_exception {N m : Nat} (three : 3≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (P Q : Fin m → Fin N) (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=red)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=red)
    (cut : ∀ i j,colour (P i) (Q j)=green)
    (Z : List (Fin N)) (distinct : Z.Nodup)
    (outside : ∀ w∈Z,∀ i,P i≠w ∧ Q i≠w)
    (oneBlue : ∀ w∈Z,∀ u v,InCut P Q u → InCut P Q v →
      colour w u=blue → colour w v=blue → u=v)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∃ (kept : List (Fin N)) (label : Fin N → Bool),kept.Nodup ∧ kept ⊆ Z ∧
      Z.length≤kept.length+1 ∧ ∀ w∈kept,ContactType colour red green P Q w (label w) := by
  have unique := at_most_one_double_branching three colour symmetric red P Q pDistinct qDistinct
    apart pClique qClique Z outside cycleFree
  have reduced : ∃ kept : List (Fin N),kept.Nodup ∧ kept ⊆ Z ∧ Z.length≤kept.length+1 ∧
      ∀ w∈kept,¬DoubleBranching colour red P Q w := by
    by_cases exceptional : ∃ w∈Z,DoubleBranching colour red P Q w
    · obtain ⟨bad,badIn,badBranches⟩ := exceptional
      let kept := Erdos556.DistinctRepresentatives.available Z [bad]
      have info : ∀ w,w∈kept ↔ w∈Z ∧ w∉[bad] :=
        fun w => Erdos556.DistinctRepresentatives.mem_available w Z [bad]
      have subset : kept ⊆ Z := fun w hw => ((info w).mp hw).1
      refine ⟨kept,distinct.filter _,subset,?_,?_⟩
      · simpa using Erdos556.DistinctRepresentatives.available_budget Z [bad] distinct
      · intro w hw branches
        have same := unique bad badIn w (subset hw) badBranches branches
        exact ((info w).mp hw).2 (by simpa only [List.mem_singleton] using same.symm)
    · exact ⟨Z,distinct,(fun _ member => member),(by omega),
        fun w hw branch => exceptional ⟨w,hw,branch⟩⟩
  obtain ⟨kept,keptDistinct,subset,stock,noBranch⟩ := reduced
  have typed (w : Fin N) (hw : w∈kept) : ∃ side : Bool,ContactType colour red green P Q w side :=
    recruit_actual_contact_type three colour symmetric red green blue rg rb gb P Q pDistinct qDistinct apart
      cut w (fun i => Ne.symm (outside w (subset hw) i).1) (fun i => Ne.symm (outside w (subset hw) i).2)
      (oneBlue w (subset hw)) (noBranch w hw) cycleFree
  classical
  let label : Fin N → Bool := fun w => if hw : w∈kept then Classical.choose (typed w hw) else false
  refine ⟨kept,label,keptDistinct,subset,stock,?_⟩
  intro w hw
  simpa [label,hw] using Classical.choose_spec (typed w hw)

def classMembers {N : Nat} (kept : List (Fin N)) (label : Fin N → Bool) (side : Bool) : List (Fin N) :=
  kept.filter (fun w => label w==side)

theorem mem_class {N : Nat} (kept : List (Fin N)) (label : Fin N → Bool)
    (side : Bool) (w : Fin N) : w∈classMembers kept label side ↔ w∈kept ∧ label w=side := by
  simp [classMembers]

theorem classes_partition_lengths {N : Nat} (kept : List (Fin N)) (label : Fin N → Bool) :
    (classMembers kept label false).length+(classMembers kept label true).length=kept.length := by
  induction kept with
  | nil => rfl
  | cons w kept ih =>
    cases flag : label w <;> simp [classMembers,List.filter_cons,flag] at * <;> omega

theorem classes_disjoint {N : Nat} (kept : List (Fin N)) (label : Fin N → Bool) :
    ∀ x∈classMembers kept label false,∀ y∈classMembers kept label true,x≠y := by
  intro x hx y hy same
  have first := ((mem_class kept label false x).mp hx).2
  have last := ((mem_class kept label true y).mp hy).2
  rw [same,last] at first
  contradiction

#check recruit_after_one_exception
end Erdos556External.NucleusTypedReserve
