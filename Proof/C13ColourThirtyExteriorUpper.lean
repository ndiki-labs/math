module
import all C13ThirtyDenseRemainder

/-! In the eleven-edge triangular case, every surviving exterior block
of order thirty has at most 208 edges. -/
namespace Erdos556External.C13ColourThirtyExteriorUpper

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourOrder48TriangleEleven (LargeExterior)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13SmallCliquePhysicalCut (exterior)
open C13Order48TriangleElevenBipartite (loss)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation edge_count)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem triangle_of_min_degree {n : Nat} (G : Graph n) (order : n=30)
    (nonBip : ¬(relation G).Bipartite) (minimum : ∀ i,13≤G.degreeIn (List.finRange n) i) :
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
  have lower : 13*k≤C13PartitionEdgeLedger.directed G A Finset.univ := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have bound := Finset.sum_le_sum (s:=A) (f:=fun _=>13) fun x _=> (degree x).symm ▸ minimum x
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
  omega

def ExteriorWithThirtyCap {n : Nat} {G : Graph n} (T : Triangular G) : Prop :=
  let F := relation (inducedExterior G (exterior T))
  ∃ D : C13PathBlockDecomposition.Blocks F,
    ∃ B∈D.decomposition.blocks, 30≤B.order ∧
      (F.induced B.vertex).IsTwoConnected ∧ ¬(F.induced B.vertex).Bipartite ∧
      206≤(F.induced B.vertex).edgeCount+loss B.order ∧
      (B.order=30 → (F.induced B.vertex).edgeCount≤208 ∧
        ((F.induced B.vertex).edgeCount=208 →
          (∀ i,13≤(F.induced B.vertex).degreeIn (List.finRange B.order) i) ∧
          (booleanView (F.induced B.vertex)).ContainsCycle 3))

theorem add_cap {n : Nat} {G : Graph n} {T : Triangular G}
    (avoid : ¬G.ContainsCycle 13) (noSix : ¬∃ f : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true)
    (old : C13ColourExteriorThirty.ExteriorAtLeastThirty T) : ExteriorWithThirtyCap T := by
  classical
  obtain ⟨D,B,mem,large,two,nonBip,stock⟩ := old
  refine ⟨D,B,mem,large,two,nonBip,stock,?_⟩
  intro bOrder
  let F := relation (inducedExterior G (exterior T))
  let E : Fin B.order ↪ Fin n := (⟨B.vertex,B.injective⟩ : Fin B.order ↪ Fin (exterior T).card).trans
    (exteriorEmbedding (exterior T))
  let S := Finset.univ.map E
  have sOrder : S.card=B.order := by simp [S]
  let J := G.induced E E.injective
  have same : relation J=F.induced B.vertex := rfl
  have paid : (F.induced B.vertex).edgeCount=G.edgeCountIn S.toList := by
    rw [←same,edge_count]
    exact ((priorTuran% C13PentagonPartitionBudget Erdos556External.C13PentagonPartitionBudget.induce_eq)
      G E).symm
  have noSeven : C13DenseRemainderDeletion.NoSeven G := by
    rintro ⟨f,edges⟩
    let small : Fin 6 ↪ Fin 7 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
    exact noSix ⟨small.trans f,fun i j hij=>edges (small i) (small j) (fun h=>hij (small.injective h))⟩
  have impossible (H : C13DenseRemainderDeletion.Bip G S) : False := by
    obtain ⟨colour,proper⟩ := H
    let relate (i : Fin B.order) := S.equivFin ⟨E i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have realizes (i : Fin B.order) : exteriorEmbedding S (relate i)=E i := by
      change (S.equivFin.symm (S.equivFin ⟨E i,_⟩)).val=E i
      rw [Equiv.symm_apply_apply]
    apply nonBip
    refine ⟨colour∘relate,?_⟩
    intro i j edge
    apply proper
    change G.adj (exteriorEmbedding S (relate i)) (exteriorEmbedding S (relate j))=true
    rw [realizes,realizes]
    exact edge
  refine ⟨?_,?_⟩
  · by_contra! dense
    rw [paid] at dense
    exact impossible (C13ThirtyDenseRemainder.bipartite G S (sOrder.trans bOrder)
      (by omega) avoid noSeven)
  intro exactOrder
  have minimum : ∀ i,13≤(F.induced B.vertex).degreeIn (List.finRange B.order) i := by
    intro i
    by_contra! low
    change (F.induced B.vertex).degreeIn (List.finRange B.order) i<13 at low
    rw [paid] at exactOrder
    have tally : (C13CliqueTenRowLedger.row G S (E i)).card=(F.induced B.vertex).degreeIn (List.finRange B.order) i := by
      classical
      change (C13CliqueTenRowLedger.row G (Finset.univ.map E) (E i)).card=_
      rw [C13CliqueTenRowLedger.by_image,RamseyC9.Graph.degreeIn,List.countP_eq_length_filter]
      rw [←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _))]
      congr
      ext j
      simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,Finset.mem_filter,
        Finset.mem_univ,decide_eq_true_eq]
      rfl
    have here : E i∈S := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    apply impossible (C13ThirtyDenseRemainder.when_cheap G S (sOrder.trans bOrder) (by omega) avoid noSeven ?_)
    exact ⟨E i,here,by omega⟩
  refine ⟨minimum,?_⟩
  apply (C12RimSplice.exact_iff _).mp
  rw [C13ColourBlockFrontier.relation_view,←same]
  apply (C12RimSplice.exact_iff J).mpr
  apply triangle_of_min_degree J bOrder (by rw [same];exact nonBip)
  intro i
  have equal : J.degreeIn (List.finRange B.order) i=(relation J).degreeIn (List.finRange B.order) i := by
    unfold RamseyC12.Graph.degreeIn RamseyC9.Graph.degreeIn
    congr 1
    funext j
    cases hadj : J.adj i j <;> simp [relation,hadj]
  rw [equal,same]
  exact minimum i

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H, ∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 48≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (∃ T : Triangular G,Nonempty (Survives T) ∧
        (B.order=48→T.route.length≤15) ∧
        (B.order=49→T.route.length≤16) ∧
        (B.order=48→T.a=0→T.route.length=11→ExteriorWithThirtyCap T)) := by
  obtain ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,S,at48,at49,out⟩ :=
    C13ColourExteriorThirty.reduce colour symm avoid
  exact ⟨c,D,B,mem,lo,floor,two,noCycle,stable,noSix,T,S,at48,at49,
    fun order tri eleven=>add_cap noCycle noSix (out order tri eleven)⟩

#print axioms reduce
end Erdos556External.C13ColourThirtyExteriorUpper
