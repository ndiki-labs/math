module
import all C13Order46ShortClean
import all C13Order45Dense29
import all C13Order45ReturnCounts

/-! Christian Hissibini, private. Pay for a light row with six contacts and a marked row
separately on the actual clean shores. -/
namespace Erdos556External.C13Order47CleanAtSix

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13SixGoodCut (kept)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C13Order44DenseCut (DenseParts atMostOneMarked)
open C13Order44CleanFee (clean)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0


theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (D : DenseParts G (exterior T))
    (avoid : ¬G.ContainsCycle 13) (f : Fin n → Nat) (top : Nat) (topLow : 5≤top)
    (maxMark : ∀ z∈marked T,f z≤top) (maxLight : ∀ z∈light T,f z≤6)
    (separated : ∀ {x y}, x∈light T→y∈light T→6≤f x→6≤f y→
      On (relation G) 4 x y (↑(exterior T) : Set (Fin n))→False) :
    (∑ z∈exterior T,f z) ≤ 5*(exterior T).card+max (top-5) 1*(exterior T\clean D).card+top-3 := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let U := kept G D.A D.B 1
  let V := kept G D.B D.A 1
  let C := U∪V
  let R := W\C
  let H := C.filter (fun z=>z∈L ∧ 6≤f z)
  let P := M∩C
  let b := max (top-5) 1
  have mW : M⊆W := Finset.filter_subset _ _
  have u := Finset.filter_subset (fun x=>C13SixGoodCut.defect G D.B x≤1) D.A
  have v := Finset.filter_subset (fun x=>C13SixGoodCut.defect G D.A x≤1) D.B
  have cW : C⊆W := by
    change U∪V⊆exterior T
    rw [←D.cover]
    exact Finset.union_subset_union u v
  have apart : Disjoint C R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : C∪R=W := Finset.union_sdiff_of_subset cW
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover] at sizes
  have once {A B : Finset (Fin n)} (sep : Disjoint A B) (covers : A∪B=W)
      (room : 6≤(kept G A B 1).card) (far : 11≤B.card) :
      ((kept G A B 1).filter (fun z=>z∈L ∧ 6≤f z)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xs,xL,xf⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys,yL,yf⟩ := Finset.mem_filter.mp hy
    obtain ⟨path⟩ := C13SixGoodCut.even G sep 1 (r:=2) (by decide) (by omega) (by omega) xs ys ne
    rw [covers] at path
    exact separated xL yL xf yf path
  have aOnce := once D.apart D.cover D.cleanA D.balanceB
  have bOnce := once D.apart.symm (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA
  have countH : H.card≤2 := by
    change ((U∪V).filter (fun z=>z∈L ∧ 6≤f z)).card≤2
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add aOnce bOnce)
  have countP : P.card≤1 := C13Order46ShortClean.cleanMark T D avoid
  have forClean (z : Fin n) (hz : z∈C) :
      f z≤5+(if z∈H then 1 else 0)+(if z∈P then top-5 else 0) := by
    by_cases hM : z∈M
    · have hP : z∈P := Finset.mem_inter.mpr ⟨hM,hz⟩
      have hSmall := maxMark z hM
      simp only [hP,ite_true]
      omega
    have hL : z∈L := Finset.mem_sdiff.mpr ⟨cW hz,hM⟩
    by_cases grade : 6≤f z
    · have hH : z∈H := Finset.mem_filter.mpr ⟨hz,hL,grade⟩
      have hSmall := maxLight z hL
      simp only [hH,ite_true]
      omega
    omega
  have filterH : C.filter (·∈H)=H := by
    ext z
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  have filterP : C.filter (·∈P)=P := by
    ext z
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h).2,h⟩⟩
  have spent := Finset.sum_le_sum forClean
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,
    filterH,filterP,Finset.sum_const,Finset.sum_const,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one] at spent
  have smallMark := Nat.mul_le_mul_right (top-5) countP
  have cleanTotal : (∑ z∈C,f z)≤5*C.card+top-3 := by omega
  have forDirty (z : Fin n) (hz : z∈R) : f z≤5+b := by
    have hzW := Finset.sdiff_subset hz
    by_cases hM : z∈M
    · have hi := maxMark z hM
      have bound : top-5≤b := Nat.le_max_left _ _
      omega
    have lo := maxLight z (Finset.mem_sdiff.mpr ⟨hzW,hM⟩)
    have bound : 1≤b := Nat.le_max_right _ _
    omega
  have dirty := Finset.sum_le_sum forDirty
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_add] at dirty
  have joined := Finset.sum_union (f:=f) apart
  rw [cover] at joined
  change (∑ z∈W,f z) ≤ 5*W.card+b*R.card+top-3
  rw [Nat.mul_comm b R.card]
  omega

#print axioms paid
end Erdos556External.C13Order47CleanAtSix
