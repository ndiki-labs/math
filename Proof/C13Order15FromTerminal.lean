module
public meta import Lean.PrivateName
import all C13Order15History

/-! Christian Hissibini, private. The order-fifteen proof consumes the
exact terminal theorem on thirteen vertices. Stops of the contractions
and the low-degree branch of the terminal theorem are discharged here. -/
namespace Erdos556External.C13Order15FromTerminal

open SimpleGraph RamseyC9 C13StabilityRecruitment
open C13ContractibleEdge (contracted)
open C13F0Transport (Kernel)
open C13StabilityOnColourBlocks (actual)
open ActualOddBase (labelled)
open scoped Classical
set_option autoImplicit false

def Terminal13 : Prop :=
  ∀ G : Graph 13,G.IsTwoConnected → (¬G.HasCycleAtLeast 13) → 53<G.edgeCount →
    (∃ x y,x≠y ∧ G.degreeIn (List.finRange 13) x≤3 ∧ G.degreeIn (List.finRange 13) y≤3) ∨
      Nonempty (Kernel (actual G))

macro "terminalLabel%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13LabelledRim name.getId))

private theorem terminal_at (base : Terminal13) {n : Nat} (order : n=13)
    (G : Graph n) (two : G.IsTwoConnected) (short : ¬G.HasCycleAtLeast 13) (dense : 53<G.edgeCount) :
    (∃ x y,x≠y ∧ G.degreeIn (List.finRange n) x≤3 ∧ G.degreeIn (List.finRange n) y≤3) ∨
      Nonempty (Kernel (actual G)) := by
  subst n
  exact base G two short dense

private theorem count_without {V : Type} [Fintype V] (x : V) :
    Fintype.card ↥({x}ᶜ : Set V)=Fintype.card V-1 := by
  rw [Fintype.card_compl_set ({x} : Set V)]
  exact congrArg (Fintype.card V - ·) (Fintype.card_subtype_eq x)

set_option maxHeartbeats 4000000 in
theorem recruit (terminal : Terminal13) : Order15.{0} := by
  classical
  intro V finite order G deletion ceiling dense
  by_cases start : Admissible G
  swap
  · exact C13ShortStop.short_stop G (by omega) (by omega) deletion ceiling (by omega) start
  obtain ⟨one⟩ := C13ShortContraction.choose G (by omega) deletion start
  let W := ↥({one.removed}ᶜ : Set V)
  let H : SimpleGraph W := contracted G one.removed one.anchor
  have hNat : Nat.card W=14 := by
    have eq := count_without one.removed
    simp only [←Nat.card_eq_fintype_card] at eq order
    change Nat.card W=Nat.card V-1 at eq
    rw [eq,order]
  have hOrder : Fintype.card W=14 := Nat.card_eq_fintype_card.symm.trans hNat
  obtain ⟨hCeiling,hDense⟩ := C13ShortContraction.descend G one (by omega) ceiling (by omega)
  have hDense' : 5*Fintype.card W-12<H.edgeSet.ncard := by
    rw [←Nat.card_eq_fintype_card]
    simpa only [←Nat.card_eq_fintype_card] using hDense
  by_cases onward : Admissible H
  swap
  · obtain ⟨K⟩ := C13ShortStop.short_stop H (by omega) (by omega) one.kept hCeiling hDense' onward
    exact C13F0Lift.lift_kernel G one.removed one.anchor one.adjacent ceiling K
  obtain ⟨two⟩ := C13ShortContraction.choose H (by omega) one.kept onward
  let U := ↥({two.removed}ᶜ : Set W)
  let J : SimpleGraph U := contracted H two.removed two.anchor
  have jNat : Nat.card U=13 := by
    have eq := count_without two.removed
    simp only [←Nat.card_eq_fintype_card] at eq
    change Nat.card U=Nat.card W-1 at eq
    rw [eq,hNat]
  have jOrder : Fintype.card U=13 := Nat.card_eq_fintype_card.symm.trans jNat
  obtain ⟨jCeiling,jDense⟩ := C13ShortContraction.descend H two (by omega) hCeiling hDense'
  have budget : 53<J.edgeSet.ncard := by
    have fixed : 5*Nat.card U-12<J.edgeSet.ncard := by
      simpa only [←Nat.card_eq_fintype_card] using jDense
    rwa [jNat] at fixed
  let F := labelled J
  have pressure : 53<F.edgeCount := by
    have jEdges := SelectedDegreeBudget.labelled_edges J
    rw [←coe_edgeFinset,Set.ncard_coe_finset] at budget
    change F.edgeCount=J.edgeFinset.card at jEdges
    exact jEdges.symm ▸ budget
  have room : 3≤Fintype.card U := by rw [jOrder];decide
  have connected := (terminalLabel% Erdos556External.C13LabelledRim.two_connected) J room two.kept
  have ceilingF := (terminalLabel% Erdos556External.C13LabelledRim.no_long_cycle) J jCeiling
  let f := Fintype.equivFin U
  rcases terminal_at terminal jOrder F connected ceilingF pressure with ⟨a,b,ne,loA,loB⟩ | ⟨K⟩
  · have low (x : Fin (Fintype.card U)) (found : F.degreeIn (List.finRange _) x≤3) :
        (J.neighborSet (f.symm x)).ncard≤3 := by
      have eq := ActualOddBase.labelled_degree J x
      change F.degreeIn (List.finRange _) x=TwoPathExtension.degree J.Adj (f.symm x) at eq
      have equal : F.degreeIn (List.finRange _) x=(J.neighborSet (f.symm x)).ncard := by
        exact eq.trans (by rw [TwoPathExtension.degree];exact Nat.card_eq_fintype_card.symm)
      rwa [equal] at found
    exact (C13Order15History.excludes G order deletion ceiling dense one two (f.symm a) (f.symm b)
      (fun same=>ne (f.symm.injective same)) (low a loA) (low b loB)).elim
  obtain ⟨terminalKernel⟩ := K
  have real : Nonempty (Kernel J) :=
    terminalKernel.transport J f.symm.toEmbedding (fun _ _ edge=>edge)
  obtain ⟨KJ⟩ := real
  obtain ⟨KH⟩ := C13F0Lift.lift_kernel H two.removed two.anchor two.adjacent hCeiling KJ
  exact C13F0Lift.lift_kernel G one.removed one.anchor one.adjacent ceiling KH

#print axioms Erdos556External.C13Order15FromTerminal.recruit
end Erdos556External.C13Order15FromTerminal
