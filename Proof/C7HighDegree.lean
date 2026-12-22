module
import all C7FiveCount
namespace Erdos556External.C7HighDegree
open RamseyC12
open C7ThetaTrace C7ThetaRules
open C12ShortCircumference (relation)
open C13ColourBlockFrontier (booleanView relation_view)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000

private theorem pay {n d k : Nat} (G : Graph n) (bd : Floor (relation G) d) (h : k=5)
    (r : C12RostaFrame.Rim G k) (B : Finset (Fin n))
    (out : ∀ x∈B,C12RostaFrame.outside r x) (member : ∀ x,C12RostaFrame.outside r x→x∈B)
    (cap : ∀ x∈B,(C12RostaRed.touches r x).card≤2) :
    (∑ x∈B,(C12RostaRed.touches r x).card)≤B.card := by
  subst k
  exact C7FiveCount.count bd r B out member cap

theorem split {n d : Nat} (G : Graph n) (bd : Floor (relation G) d) : (relation G).Bipartite := by
  classical
  by_contra nonBip
  have absent := C7TriangleFree.triangle_free bd
  obtain ⟨k,three,odd,⟨r⟩,shorter⟩ := C13ActualGirth.actual_shortest_odd G nonBip
  have five : 5≤k := by
    by_contra! few
    have eq : k=3 := by omega
    exact absent ((C12RimSplice.exact_iff G).mpr (eq ▸ C12RimSplice.exactRim G r))
  let A : Finset (Fin n) := Finset.univ.map r.vertices
  let B : Finset (Fin n) := Aᶜ
  have sizeA : A.card=k := by simp [A]
  have sizes : A.card+B.card=n := by simp [B]
  have apart : Disjoint A B := by
    refine Finset.disjoint_left.mpr (fun x hx hy=>?_)
    exact (Finset.mem_compl.mp hy) hx
  have covers : A∪B=Finset.univ := Finset.union_compl A

  have lower : d*k≤C13PartitionEdgeLedger.directed G A Finset.univ := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have step (x : Fin n) : d≤(C13CliqueTenRowLedger.row G Finset.univ x).card := by
      have same : C13CliqueTenRowLedger.row G Finset.univ x=C7TriangleRows.row (relation G) x := by
        ext y
        simp only [C7TriangleRows.row,C13CliqueTenRowLedger.row,Finset.mem_filter,Finset.mem_univ,true_and]
        rfl
      rw [same,C7TriangleRows.row_size]
      exact bd.minimum x
    have bound := Finset.sum_le_sum (s:=A) (f:=fun _=>d) fun x _=>step x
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

  have outside (x : Fin n) (mem : x∈B) : C12RostaFrame.outside r x := by
    intro i hi
    exact (Finset.mem_compl.mp mem) (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have inside (x : Fin n) (free : C12RostaFrame.outside r x) : x∈B := by
    apply Finset.mem_compl.mpr
    intro inA
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp inA
    exact free i hi
  have price (x : Fin n) (mem : x∈B) : (C12RostaRed.touches r x).card≤2 :=
    C13ShortestOddRim.at_most_two_contacts G r odd five shorter x (outside _ mem)
  have value : C13PartitionEdgeLedger.directed G B A=∑ x∈B,(C12RostaRed.touches r x).card := by
    rw [C13CliqueTenRowLedger.directed_rows]
    apply Finset.sum_congr rfl
    intro x hx
    have touches : (Finset.univ.filter (fun i=>G.adj x (r.vertices i)=true))=
        C12RostaRed.touches r x := by
      ext i
      rw [Finset.mem_filter,C12RostaRed.touches_iff,G.symm]
      simp
    rw [show A=Finset.univ.map r.vertices from rfl,C13CliqueTenRowLedger.by_image,touches]
  rw [C13PartitionEdgeLedger.symmetric G A Finset.univ,←covers,
    C13CliqueTenRowLedger.cut_union_left G A B A apart,value] at lower
  have stock := bd.stock
  have small := bd.small
  by_cases isFive : k=5
  · have bound := pay G bd isFive r B outside inside price
    have scale : d*k=d*5 := congrArg (d*·) isFive
    rw [scale] at lower
    omega
  have other : k≠7 := by
    intro h
    exact bd.absent ((C12RimSplice.exact_iff G).mpr (h ▸ C12RimSplice.exactRim G r))
  have nine : 9≤k := by omega
  have minimumRim : d*9≤d*k := Nat.mul_le_mul_left d nine
  have across : (∑ x∈B,(C12RostaRed.touches r x).card)≤2*B.card := by
    have bound := Finset.sum_le_sum (s:=B) price
    simpa [Nat.mul_comm] using bound
  omega

theorem bipartite {n d : Nat} (G : RamseyC9.Graph n) (order : n≤3*d+4) (stock : 6≤d)
    (minimum : ∀ x,d≤G.degreeIn (List.finRange n) x)
    (absent : ¬ExteriorBlockReduction.ContainsExact G 7) : G.Bipartite := by
  have degree (x : Fin n) : d≤load G x := by
    rw [←C7TriangleRows.row_size]
    have row : C7TriangleRows.row G x=((List.finRange n).filter (fun y=>decide (G.Adj x y))).toFinset := by
      ext y
      simp
    rw [row,List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _)),
      ←List.countP_eq_length_filter]
    exact minimum x
  have bd : Floor G d := ⟨stock,order,degree,absent⟩
  have rel : relation (booleanView G)=G := relation_view G
  rw [←rel] at bd ⊢
  exact split _ bd

#print axioms bipartite
end Erdos556External.C7HighDegree
