module
import all C13Order44CleanFee
import all C13Order45Dense29
import all C13Order45ReturnCounts

/-! Christian Hissibini, private. Pay for the contacts on both real
shores of the dense exterior of a short return. -/
namespace Erdos556External.C13Order46ShortClean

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


theorem cleanMark {n : Nat} {G : Graph n} (T : Triangular G)
    (D : DenseParts G (exterior T)) (avoid : ¬G.ContainsCycle 13) :
    (marked T∩clean D).card≤1 := by
  have same {A B : Finset (Fin n)} (apart : Disjoint A B) (cover : A∪B=exterior T)
      (room : 6≤(kept G A B 1).card) (far : 11≤B.card)
      {x y : Fin n} (hx : x∈marked T∩kept G A B 1) (hy : y∈marked T∩kept G A B 1) : x=y :=
    Finset.card_le_one.mp (atMostOneMarked T avoid apart cover room far) x hx y hy
  have opposite {x y : Fin n} (left : x∈kept G D.A D.B 1) (right : y∈kept G D.B D.A 1)
      (xMark : x∈marked T) (yMark : y∈marked T) : False := by
    obtain ⟨P⟩ := C13SixGoodCut.odd G D.apart 1 1 (r:=4) (by decide)
      (by have := D.cleanA;omega) (by have := D.balanceB;omega)
      (by have := D.cleanA;omega) left right
    rw [D.cover] at P
    exact C13Order45ReturnCounts.noMarkedReturn T avoid ((by decide : ∀ a : Fin 3,C13SmallCliqueMarkedBlocks.threshold a≤9) T.a) (by decide) xMark yMark ⟨P⟩
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨xm,xc⟩ := Finset.mem_inter.mp hx
  obtain ⟨ym,yc⟩ := Finset.mem_inter.mp hy
  change x∈kept G D.A D.B 1∪kept G D.B D.A 1 at xc
  change y∈kept G D.A D.B 1∪kept G D.B D.A 1 at yc
  rcases Finset.mem_union.mp xc with xa|xb <;> rcases Finset.mem_union.mp yc with ya|yb
  · exact same D.apart D.cover D.cleanA D.balanceB (Finset.mem_inter.mpr ⟨xm,xa⟩) (Finset.mem_inter.mpr ⟨ym,ya⟩)
  · exact (opposite xa yb xm ym).elim
  · exact (opposite ya xb ym xm).elim
  exact same D.apart.symm (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA
    (Finset.mem_inter.mpr ⟨xm,xb⟩) (Finset.mem_inter.mpr ⟨ym,yb⟩)

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (D : DenseParts G (exterior T))
    (avoid : ¬G.ContainsCycle 13) (f : Fin n → Nat) (top : Nat) (topLow : 4≤top)
    (maxMark : ∀ z∈marked T,f z≤top) (maxLight : ∀ z∈light T,f z≤5)
    (separated : ∀ {x y}, x∈light T→y∈light T→5≤f x→5≤f y→
      On (relation G) 2 x y (↑(exterior T) : Set (Fin n))→False) :
    (∑ z∈exterior T,f z) ≤ 4*(exterior T).card+max (top-4) 1*(exterior T\clean D).card+top-2 := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let U := kept G D.A D.B 1
  let V := kept G D.B D.A 1
  let C := U∪V
  let R := W\C
  let H := C.filter (fun z=>z∈L ∧ 5≤f z)
  let P := M∩C
  let b := max (top-4) 1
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
      ((kept G A B 1).filter (fun z=>z∈L ∧ 5≤f z)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xs,xL,xf⟩ := Finset.mem_filter.mp hx
    obtain ⟨ys,yL,yf⟩ := Finset.mem_filter.mp hy
    obtain ⟨path⟩ := C13SixGoodCut.even G sep 1 (r:=1) (by decide) (by omega) (by omega) xs ys ne
    rw [covers] at path
    exact separated xL yL xf yf path
  have aOnce := once D.apart D.cover D.cleanA D.balanceB
  have bOnce := once D.apart.symm (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA
  have countH : H.card≤2 := by
    change ((U∪V).filter (fun z=>z∈L ∧ 5≤f z)).card≤2
    rw [Finset.filter_union]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add aOnce bOnce)
  have countP : P.card≤1 := cleanMark T D avoid
  have forClean (z : Fin n) (hz : z∈C) :
      f z≤4+(if z∈H then 1 else 0)+(if z∈P then top-4 else 0) := by
    by_cases hM : z∈M
    · have hP : z∈P := Finset.mem_inter.mpr ⟨hM,hz⟩
      have hSmall := maxMark z hM
      simp only [hP,ite_true]
      omega
    have hL : z∈L := Finset.mem_sdiff.mpr ⟨cW hz,hM⟩
    by_cases grade : 5≤f z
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
  have smallMark := Nat.mul_le_mul_right (top-4) countP
  have cleanTotal : (∑ z∈C,f z)≤4*C.card+top-2 := by omega
  have forDirty (z : Fin n) (hz : z∈R) : f z≤4+b := by
    have hzW := Finset.sdiff_subset hz
    by_cases hM : z∈M
    · have hi := maxMark z hM
      have bound : top-4≤b := Nat.le_max_left _ _
      omega
    have lo := maxLight z (Finset.mem_sdiff.mpr ⟨hzW,hM⟩)
    have bound : 1≤b := Nat.le_max_right _ _
    omega
  have dirty := Finset.sum_le_sum forDirty
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_add] at dirty
  have joined := Finset.sum_union (f:=f) apart
  rw [cover] at joined
  change (∑ z∈W,f z) ≤ 4*W.card+b*R.card+top-2
  rw [Nat.mul_comm b R.card]
  omega

#print axioms paid
end Erdos556External.C13Order46ShortClean
