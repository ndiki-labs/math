module
public meta import Lean.PrivateName
import all C13Order15FromTerminal
import all C13Terminal13DegreeCase
import all C13UniversalTerminal

/-! Christian Hissibini, private. The terminal argument produces a
kernel in the original graph, then the two contractions are reversed. -/
namespace Erdos556External.C13Order15Kernel

open SimpleGraph RamseyC9 C13StabilityRecruitment
open C13StabilityOnColourBlocks (actual)
open C13F0Transport (Kernel)
open scoped Classical
set_option autoImplicit false

private theorem eq_degree {n : Nat} (G : Graph n) (v : Fin n) :
    (actual G).degree v=G.degreeIn (List.finRange n) v := by
  classical
  let J := actual G
  have equal : ((List.finRange n).filter (fun w=>decide (G.Adj v w))).toFinset=J.neighborFinset v := by
    ext w
    simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,SimpleGraph.mem_neighborFinset]
    rfl
  have count := congrArg Finset.card equal
  rw [List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),J.card_neighborFinset_eq_degree,
    ←List.countP_eq_length_filter] at count
  exact count.symm

macro "order15Graph%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13StabilityOnColourBlocks name.getId))

theorem terminal13 : C13Order15FromTerminal.Terminal13 := by
  classical
  intro G two ceiling dense
  obtain ⟨H,contains,greater,hTwo,hCeiling,closed⟩ := C13Terminal13Saturation.saturate G two ceiling
  have hDense : 53<H.edgeCount := dense.trans_le greater
  have inclusion : actual G≤actual H := fun x y adj=>contains x y adj
  let L := List.finRange 13
  have smaller (v : Fin 13) : G.degreeIn L v≤H.degreeIn L v := by
    rw [←eq_degree G v,←eq_degree H v]
    exact (actual G).degree_le_of_le inclusion
  have low_pair {d : Nat} (enough : 2≤(C13Terminal13DegreeCase.low H d).card) (bound : d≤3) :
      ∃ x y : Fin 13,x≠y ∧ G.degreeIn L x≤3 ∧ G.degreeIn L y≤3 := by
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1<(C13Terminal13DegreeCase.low H d).card by omega)
    have dx : H.degreeIn L x≤d := (Finset.mem_filter.mp hx).2
    have dy : H.degreeIn L y≤d := (Finset.mem_filter.mp hy).2
    exact ⟨x,y,ne,(smaller x).trans (dx.trans bound),(smaller y).trans (dy.trans bound)⟩
  rcases C13Terminal13DegreeCase.cases H hTwo hCeiling hDense closed with l2|l3|l6
  · exact Or.inl (low_pair l2 (by decide))
  · exact Or.inl (low_pair (by omega : 2≤(C13Terminal13DegreeCase.low H 3).card) (by decide))
  have deep : 7≤((Finset.univ : Finset (Fin 13)).filter (fun v=>(actual H).degree v≤6)).card := by
    simpa only [C13Terminal13DegreeCase.low,eq_degree] using l6
  have actualClosed (x y : Fin 13) (different : x≠y) (absent : ¬(actual H).Adj x y) :
      (actual H).degree x+(actual H).degree y≤12 := by
    rw [eq_degree,eq_degree]
    exact closed x y different absent
  have edgeH : 53<(actual H).edgeSet.ncard := by
    rwa [(order15Graph% Erdos556External.C13StabilityOnColourBlocks.density) H]
  have edgeG : 53<(actual G).edgeSet.ncard := by
    rwa [(order15Graph% Erdos556External.C13StabilityOnColourBlocks.density) G]
  have kernel (I : Finset (Fin 13)) (size : I.card=7)
      (safe : ∀ x∈I,∀ y∈I,¬(actual H).Adj x y) : Nonempty (Kernel (actual G)) :=
    C13IndependentSevenKernel.kernel (actual G) (by decide) edgeG I size
      (fun x hx y hy edge=>safe x hx y hy (inclusion edge))
  rcases C13Terminal13Shape.shape (actual H) (by decide) edgeH actualClosed deep with ⟨I,size,safe⟩ | ⟨A,five,full⟩
  · exact Or.inr (kernel I size safe)
  rcases C13UniversalTerminal.structure_or_cycle (actual H) (by decide) edgeH deep A five full with
    ⟨I,size,safe⟩ | ⟨vertices,rim⟩
  · exact Or.inr (kernel I size safe)
  exfalso
  apply hCeiling
  refine ⟨13,by decide,vertices,vertices.injective,?_⟩
  intro i
  have step : cycleStep i 1=i+1 := Fin.ext rfl
  rw [step]
  exact rim i

theorem order15 : Order15.{0} := C13Order15FromTerminal.recruit terminal13

#check order15
#print axioms order15
end Erdos556External.C13Order15Kernel
