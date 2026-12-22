module
import all C13Order45ReturnCounts

/-! A marked endpoint that sees a non-endpoint has just one marked neighbour.
The same two-edge path controls the cut from the light vertices. -/
namespace Erdos556External.C13TwoStepEndpointBudget

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open C13Order45ReturnCounts (endpoints)
open scoped Classical BigOperators
set_option autoImplicit false

private theorem atMostOne {n : Nat} (G : Graph n) {W M : Finset (Fin n)} (inside : M⊆W)
    {x z : Fin n} (hx : x∈M) (off : x∉endpoints G W M 2) (hz : z∈W)
    (zx : G.adj z x=true) : (row G M z).card≤1 := by
  have own : ∀ y∈row G M z,y=x := by
    intro y hy
    by_contra unequal
    obtain ⟨hy,zy⟩ := Finset.mem_filter.mp hy
    have different : x≠y := fun eq=>unequal eq.symm
    have endNe : z≠y := fun eq=>(relation G).loopless y (eq ▸ zy)
    let first := (earOld% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
      (inside hx) hz ((relation G).symmetric zx)
    have fresh (i : Fin 2) : first.path.vertex i≠y := by
      fin_cases i
      · exact different
      exact endNe
    let path := (earOld% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.onSet)
      W first fresh (inside hy) zy
    exact off (Finset.mem_filter.mpr ⟨hx,y,hy,⟨path⟩⟩)
  exact Finset.card_le_one.mpr (fun y hy w hw=>(own y hy).trans (own w hw).symm)

theorem paid {n : Nat} (G : Graph n) (W M L : Finset (Fin n))
    (inside : M⊆W) (lights : L⊆W) :
    let E := endpoints G W M 2
    G.edgeCountIn M.toList≤(M.card-E.card)/2+E.card+(RamseyC9.edgePairs E.card).length ∧
    directed G M L≤max 1 E.card*L.card := by
  classical
  intro E
  let R := M\E
  have sub : E⊆M := Finset.filter_subset _ _
  have apart : Disjoint E R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : E∪R=M := Finset.union_sdiff_of_subset sub
  have size : R.card=M.card-E.card := Finset.card_sdiff_of_subset sub
  have cross : ∀ z∈E,(row G R z).card≤1 := by
    intro z hz
    by_contra! over
    have positive : 0<(row G R z).card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp positive
    obtain ⟨xR,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨xM,xOff⟩ := Finset.mem_sdiff.mp xR
    have one := atMostOne G inside xM xOff (inside (sub hz)) zx
    have dominates := Finset.card_le_card (Finset.filter_subset_filter (fun y=>G.adj z y=true)
      (Finset.sdiff_subset : R⊆M))
    exact (not_le_of_gt over) (dominates.trans one)
  have cuts := Finset.sum_le_sum cross
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cuts
  have free : C13SmallCliqueMarkedPathBound.Free G R 2 := by
    rintro x y ⟨P⟩
    have hx := Finset.mem_sdiff.mp (head_mem P : x∈R)
    have hy := Finset.mem_sdiff.mp (tail_mem P : y∈R)
    exact hx.2 (Finset.mem_filter.mpr ⟨hx.1,y,hy.1,
      ⟨⟨P.path,fun i=>inside (Finset.sdiff_subset (P.contained i))⟩⟩⟩)
  have subPath : G.edgeCountIn R.toList≤R.card/2 := by
    have bound := C13SmallCliqueMarkedPathBound.paid G R (by decide : 1≤2) free
    omega
  have split := (liveEdgeSplit%) G E R apart
  rw [cover] at split
  have endpointsCap := C13CliqueNineShortBudget.edges_cap G E
  constructor
  · clear * - split size endpointsCap cuts subPath
    omega
  rw [symmetric G M L,directed_rows]
  have cost (z : Fin n) (hz : z∈L) : (row G M z).card≤max 1 E.card := by
    by_cases meets : (row G R z).Nonempty
    · obtain ⟨x,hx⟩ := meets
      obtain ⟨xR,zx⟩ := Finset.mem_filter.mp hx
      obtain ⟨xM,xOff⟩ := Finset.mem_sdiff.mp xR
      exact (atMostOne G inside xM xOff (lights hz) zx).trans (le_max_left _ _)
    have tight : row G M z⊆E := by
      intro x hx
      by_contra xOff
      obtain ⟨xM,zx⟩ := Finset.mem_filter.mp hx
      exact meets ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xM,xOff⟩,zx⟩⟩
    exact (Finset.card_le_card tight).trans (le_max_right _ _)
  have sum := Finset.sum_le_sum cost
  rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum

#print axioms paid
end Erdos556External.C13TwoStepEndpointBudget
