module
import all C13StabilityCore
import all Erdos556External.KopylovBudget

/-! Christian Hissibini, private. At order fifteen, four controlled
deletions from the contraction history are incompatible with the
saturated six-disintegration bound. -/
namespace Erdos556External.C13Order15DeletionBudget

open RamseyC9 ThresholdSaturation
set_option autoImplicit false

private theorem bound_eleven (G : Graph 15) (connected : G.IsTwoConnected)
    (ceiling : ¬G.HasCycleAtLeast 13) (dense : 63<G.edgeCount)
    (xs : List (Fin 15)) (once : xs.Nodup) (length : xs.length=11) :
    G.edgeCountIn xs≤45 := by
  classical
  obtain ⟨H,adj,greater,two,short,saturated⟩ :=
    exists_two_connected_saturated_extension G (by decide) connected ceiling
  obtain ⟨all⟩ := H.exists_degreeCore 6 (List.finRange 15) (List.nodup_finRange 15)
  have hEmpty : all.vertices=[] :=
    C13StabilityCore.saturated_core_empty H (by decide) two saturated short (by omega) all
  obtain ⟨part⟩ := G.exists_degreeCore 6 xs once
  have sub : part.vertices⊆all.vertices := by
    refine all.keeps part.vertices part.nodup (fun j _=>List.mem_finRange j) ?_
    intro v hv
    have row := part.min_degree v hv
    have monotone : G.degreeIn part.vertices v≤H.degreeIn part.vertices v := by
      unfold Graph.degreeIn
      have count (ys : List (Fin 15)) :
          ys.countP (fun w=>decide (G.Adj v w))≤ys.countP (fun w=>decide (H.Adj v w)) := by
        induction ys with
        | nil => simp
        | cons w rest ih =>
          by_cases first : G.Adj v w
          · have second := adj v w first
            simp [List.countP_cons,first,second,ih]
          by_cases second : H.Adj v w <;> simp [List.countP_cons,first,second] <;> omega
      exact count part.vertices
    exact row.trans_le monotone
  have empty : part.vertices=[] := by
    rw [hEmpty] at sub
    exact List.subset_nil.mp sub
  have budget := part.refined_budget
  rw [length,empty] at budget
  have cap : deletionBudget 6 11=45 := by decide
  rw [cap] at budget
  have nothing : G.edgeCountIn []=0 := rfl
  rw [nothing] at budget
  omega

theorem excludes_low_history (G : Graph 15) (connected : G.IsTwoConnected)
    (ceiling : ¬G.HasCycleAtLeast 13) (dense : 63<G.edgeCount)
    (a b c d : Fin 15) (da : G.degreeIn (List.finRange 15) a≤5)
    (db : G.degreeIn ((List.finRange 15).erase a) b≤4)
    (dc : G.degreeIn (((List.finRange 15).erase a).erase b) c≤3)
    (dd : G.degreeIn ((((List.finRange 15).erase a).erase b).erase c) d≤3)
    (bFree : b≠a) (cFree : c≠a ∧ c≠b) (dFree : d≠a ∧ d≠b ∧ d≠c) : False := by
  classical
  let original := List.finRange 15
  let one := original.erase a
  let two := one.erase b
  let three := two.erase c
  let four := three.erase d
  have sa : a∈original := List.mem_finRange a
  have onceOne : one.Nodup := (List.nodup_finRange 15).erase a
  have onceTwo : two.Nodup := onceOne.erase b
  have onceThree : three.Nodup := onceTwo.erase c
  have sb : b∈one := (List.nodup_finRange 15).mem_erase_iff.mpr ⟨bFree,List.mem_finRange b⟩
  have sc : c∈two := onceOne.mem_erase_iff.mpr ⟨cFree.2,
    (List.nodup_finRange 15).mem_erase_iff.mpr ⟨cFree.1,List.mem_finRange c⟩⟩
  have sd : d∈three := onceTwo.mem_erase_iff.mpr ⟨dFree.2.2,
    onceOne.mem_erase_iff.mpr ⟨dFree.2.1,
      (List.nodup_finRange 15).mem_erase_iff.mpr ⟨dFree.1,List.mem_finRange d⟩⟩⟩
  have size : four.length=11 := by
    dsimp only [four,three,two,one]
    rw [List.length_erase_of_mem sd,List.length_erase_of_mem sc,List.length_erase_of_mem sb,
      List.length_erase_of_mem sa]
    decide
  have cap := bound_eleven G connected ceiling dense four (onceThree.erase d) size
  have lossA := G.edgeCountIn_erase sa
  have lossB := G.edgeCountIn_erase sb
  have lossC := G.edgeCountIn_erase sc
  have lossD := G.edgeCountIn_erase sd
  change G.edgeCountIn (List.finRange 15)=G.edgeCountIn one+G.degreeIn original a at lossA
  rw [G.edgeCountIn_finRange] at lossA
  change G.edgeCountIn one=G.edgeCountIn two+G.degreeIn one b at lossB
  change G.edgeCountIn two=G.edgeCountIn three+G.degreeIn two c at lossC
  change G.edgeCountIn three=G.edgeCountIn four+G.degreeIn three d at lossD
  change G.degreeIn original a≤5 at da
  change G.degreeIn one b≤4 at db
  change G.degreeIn two c≤3 at dc
  change G.degreeIn three d≤3 at dd
  omega

#print axioms excludes_low_history
end Erdos556External.C13Order15DeletionBudget
