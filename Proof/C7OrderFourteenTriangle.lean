module
import all C7OrderFourteenMinimum

/-! The minimum-degree step forces a triangle at order fourteen. The
shortest odd rim counts its actual internal edges and exterior contacts. -/
namespace Erdos556External.C7OrderFourteenTriangle
open RamseyC12
open C12ShortCircumference (relation)
open C13ColourBlockFrontier (booleanView relation_view)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem triangle_of_min_degree {n d : Nat} (G : Graph n) (margin : 2*n<5*d)
    (nonBip : ¬(relation G).Bipartite) (minimum : ∀ i,d≤G.degreeIn (List.finRange n) i) :
    G.ContainsCycle 3 := by
  classical
  by_contra absent
  obtain ⟨k,three,odd,⟨r⟩,shorter⟩ := C13ActualGirth.actual_shortest_odd G nonBip
  have five : 5≤k := by
    by_contra! few
    have eq : k=3 := by omega
    exact absent (eq ▸ C12RimSplice.exactRim G r)
  let A : Finset (Fin n) := Finset.univ.map r.vertices
  let B : Finset (Fin n) := Aᶜ
  have sizeA : A.card=k := by simp [A]
  have sizes : A.card+B.card=n := by simp [B]
  have apart : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun x hx hy=>?_)
    exact (Finset.mem_compl.mp hy) hx
  have covers : A∪B=Finset.univ := Finset.union_compl A
  have degree (x : Fin n) : (C13CliqueTenRowLedger.row G Finset.univ x).card=
      G.degreeIn (List.finRange n) x := by
    rw [Graph.degreeIn,List.countP_eq_length_filter,
      ←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _))]
    congr
    ext y
    simp [C13CliqueTenRowLedger.row]
  have lower : d*k≤C13PartitionEdgeLedger.directed G A Finset.univ := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have bound := Finset.sum_le_sum (s:=A) (f:=fun _=>d) fun x _=> (degree x).symm ▸ minimum x
    simpa [sizeA,Nat.mul_comm] using bound
  have rimOrder : A.toList.Perm ((List.finRange k).map r.vertices) := by
    apply (List.perm_ext_iff_of_nodup A.nodup_toList ((List.nodup_finRange _).map r.vertices.injective)).mpr
    intro x
    simp [A]
  have inner := C13ShortestOddRim.rim_ceiling G r odd shorter
  have tally := G.edgeCountIn_induced r.vertices r.vertices.injective (List.finRange k)
  rw [Graph.edgeCountIn_finRange,←G.edgeCountIn_perm rimOrder] at tally
  have diagonalCap : C13PartitionEdgeLedger.directed G A A≤2*k := by
    rw [C13PartitionEdgeLedger.diagonal,←tally]
    omega
  have across : C13PartitionEdgeLedger.directed G B A≤2*B.card := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have row (x : Fin n) (mem : x∈B) : (C13CliqueTenRowLedger.row G A x).card≤2 := by
      have outside : C12RostaFrame.outside r x := by
        intro i hi
        exact (Finset.mem_compl.mp mem) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
      have touches : (Finset.univ.filter (fun i=>G.adj x (r.vertices i)=true))=
          C12RostaRed.touches r x := by
        ext i
        rw [Finset.mem_filter,C12RostaRed.touches_iff,G.symm]
        simp
      rw [show A=Finset.univ.map r.vertices from rfl,C13CliqueTenRowLedger.by_image,touches]
      exact C13ShortestOddRim.at_most_two_contacts G r odd five shorter x outside
    have bound := Finset.sum_le_sum (s:=B) row
    simpa [Nat.mul_comm] using bound
  rw [C13PartitionEdgeLedger.symmetric G A Finset.univ,←covers,
    C13CliqueTenRowLedger.cut_union_left G A B A apart] at lower
  have minimumRim : d*5≤d*k := Nat.mul_le_mul_left d five
  omega

theorem triangle (G : RamseyC9.Graph 14) (odd : ¬G.Bipartite) (dense : 42≤G.edgeCount)
    (absent : ¬ExteriorBlockReduction.ContainsExact G 7) : ExteriorBlockReduction.ContainsExact G 3 := by
  let F := booleanView G
  have same : relation F=G := relation_view G
  have minimum := C7OrderFourteenMinimum.minimum G odd dense absent
  have degree (i : Fin 14) : F.degreeIn (List.finRange 14) i=(relation F).degreeIn (List.finRange 14) i := by
    unfold RamseyC12.Graph.degreeIn RamseyC9.Graph.degreeIn
    congr 1
    funext j
    cases hadj : F.adj i j <;> simp [relation,hadj]
  have positive : ∀ i,6≤F.degreeIn (List.finRange 14) i := by
    intro i
    rw [degree,same]
    exact minimum i
  exact same ▸ (C12RimSplice.exact_iff F).mpr
    (triangle_of_min_degree F (d:=6) (by decide) (by rw [same];exact odd) positive)

#print axioms triangle
end Erdos556External.C7OrderFourteenTriangle
