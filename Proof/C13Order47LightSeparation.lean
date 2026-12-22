module
import all C13Order47ShortBudget

/-! Christian Hissibini, private. High light rows with mutual distance
at least three have disjoint exterior neighbourhoods. Count the edges
through those rows and the sum of the contacts of the light rows. -/
namespace Erdos556External.C13Order47LightSeparation

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false

theorem whole {n r : Nat} (G : Graph n) (W L : Finset (Fin n)) (inside : L⊆W)
    (width : W.card≤34) (avoid : ¬G.ContainsCycle 13)
    (f : Fin n→Nat) (top first : Nat) (cap : ∀ z∈L,f z≤top)
    (noClique : ¬∃ K : Fin (r+1) ↪ Fin n,∀ i j,i≠j→G.adj (K i) (K j)=true)
    (apart : ∀ {x y}, x∈L→y∈L→first≤f x→first≤f y→∀ s : Fin 2,
      On (relation G) (s.val+1) x y (↑W : Set (Fin n))→False) :
    ∃ h≤L.card,G.edgeCountIn L.toList≤SimpleGraph.turanNumber (L.card-h) r+(L.card-h) ∧
      (∑ z∈L,f z)≤top*h+(first-1)*(L.card-h) ∧
      G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (W.card-h)+(W.card-h) := by
  let H := L.filter (fun z=>first≤f z)
  let R := L \ H
  have hSub : H⊆L := Finset.filter_subset _ _
  have split : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have hSize := Finset.card_union_of_disjoint split
  rw [cover] at hSize
  have hZero : directed G H H=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨xL,xSize⟩ := Finset.mem_filter.mp hx
    obtain ⟨yL,ySize⟩ := Finset.mem_filter.mp hy
    apply ite_eq_right
    intro near
    let P := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
      (inside xL) (inside yL) near
    exact apart xL yL xSize ySize 0 P
  rw [diagonal] at hZero
  have cross (V : Finset (Fin n)) (clean : V⊆W) : directed G H V≤V.card := by
    rw [symmetric G H V,directed_rows]
    have each (z : Fin n) (hz : z∈V) : (row G H z).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra different
      obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
      obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
      obtain ⟨xL,xSize⟩ := Finset.mem_filter.mp xH
      obtain ⟨yL,ySize⟩ := Finset.mem_filter.mp yH
      let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
        W (inside xL) (clean hz) (inside yL)
        different ((relation G).symmetric zx) zy
      exact apart xL yL xSize ySize 1 P
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have crossLight := cross R (Finset.sdiff_subset.trans inside)
  have edges := (liveEdgeSplit%) G H R split
  rw [cover] at edges
  have right := C13Order45TuranReturn.inducedCap (r:=r) G R noClique
  have strong (z : Fin n) (hz : z∈H) : f z≤top := cap z (hSub hz)
  have weak (z : Fin n) (hz : z∈R) : f z≤first-1 := by
    obtain ⟨atL,notStrong⟩ := Finset.mem_sdiff.mp hz
    by_contra! big
    exact notStrong (Finset.mem_filter.mpr ⟨atL,by omega⟩)
  have strongSum := Finset.sum_le_sum strong
  have weakSum := Finset.sum_le_sum weak
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at strongSum weakSum
  have fee := Finset.sum_union (f:=f) split
  rw [cover] at fee
  have paidL : G.edgeCountIn L.toList≤SimpleGraph.turanNumber R.card r+R.card := by omega
  have paidFee : (∑ z∈L,f z)≤top*H.card+(first-1)*R.card := by
    rw [Nat.mul_comm top,Nat.mul_comm (first-1)]
    omega
  let U := W\H
  have inW := hSub.trans inside
  have sep : Disjoint H U := Finset.disjoint_left.mpr (fun _ h k=>(Finset.mem_sdiff.mp k).2 h)
  have union : H∪U=W := Finset.union_sdiff_of_subset inW
  have uSize : U.card=W.card-H.card := Finset.card_sdiff_of_subset inW
  have capW := C13SmallCliqueExteriorCaps.paid G U
    ((Finset.card_le_card (by exact Finset.sdiff_subset : U⊆W)).trans width) avoid
  have wholeCross := cross U Finset.sdiff_subset
  have wholeEdges := (liveEdgeSplit%) G H U sep
  rw [union] at wholeEdges
  have full : G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap U.card+U.card := by omega
  rw [uSize] at full
  have lSize : L.card-H.card=R.card := by omega
  exact ⟨H.card,Finset.card_le_card hSub,lSize.symm ▸ paidL,lSize.symm ▸ paidFee,full⟩

#print axioms whole

end Erdos556External.C13Order47LightSeparation
