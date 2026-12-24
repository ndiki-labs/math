module
import all C13SmallCliqueLongReturns
import all C13Order47TriangleElevenKopylov
import all C13Order45TuranReturn

/-! On the 32-vertex short-core exterior, a second maximal triangle
has a long return. The four-clique bound removes the large-block
excess from the exterior payment. -/
namespace Erdos556External.C13Order47TriangleElevenExteriorReturn

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueNineShortBudget
open C13PartitionEdgeLedger (symmetric)
open C13SmallCliqueMarkedBlocks
open C12ShortCircumference (relation edge_count)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem localBound {n : Nat} (G : RamseyC9.Graph n) (room : n≤29)
    (mark : Fin n→Prop) (free : Free G mark 0) (connected : G.IsTwoConnected)
    (short : ¬G.HasCycleAtLeast 17) (avoid : ¬(C13ColourBlockFrontier.booleanView G).ContainsCycle 13)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j))
    (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j)) :
    G.edgeCount≤base 0*(n-1)+charge 0*((light mark).card-1) := by
  by_cases small : n≤25
  · have cap := (smallLocal%) G 0 (by omega) mark free connected short avoid noSeven
    have ex : excess 0 n=0 := by unfold excess;simp;omega
    simpa [ex] using cap
  by_cases long : G.HasCycleAtLeast 13
  · obtain ⟨c,len,w,once,cycle⟩ := long
    obtain ⟨R,_⟩ := (smallCliqueCycleRim%) G w once cycle
    have lights := (priorTuran% C13SmallCliqueMarkedBlocks Erdos556External.C13SmallCliqueMarkedBlocks.sparse_marks)
      0 R len mark free connected
    have e := C13Order47TriangleElevenKopylov.paid G (by omega) room connected short noFour
    simp only [base,charge,Fin.val_zero,Nat.sub_zero,Nat.zero_add,Nat.one_mul]
    omega
  have cap := KopylovOdd.kopylov_odd (m:=6) G (by decide) (by omega) connected long
  have exactBound : G.edgeCount≤max (15+6*(n-6)) (55+2*(n-11)) := by
    have little : n-2*6+1=n-11 := by omega
    rw [little] at cap
    exact cap
  have e : G.edgeCount≤6*(n-1) := by
    have choose : max (15+6*(n-6)) (55+2*(n-11))≤6*(n-1) := by omega
    exact exactBound.trans choose
  simp only [base,charge,Fin.val_zero,Nat.sub_zero,Nat.zero_add,Nat.one_mul]
  omega

private theorem bill {n : Nat} (G : RamseyC9.Graph n) (room : n≤29)
    (mark : Fin n→Prop) (free : Free G mark 0) (short : ¬G.HasCycleAtLeast (17))
    (avoid : ¬(C13ColourBlockFrontier.booleanView G).ContainsCycle 13)
    (noFour : ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j))
    (noSeven : ¬∃ f : Fin 7 ↪ Fin n,∀ i j,i≠j→G.Adj (f i) (f j)) :
    G.edgeCount≤base 0*(n-1)+charge 0*((light mark).card-1) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases empty : G.edgeCount=0
    · omega
    have two : 2≤n := by
      apply Nat.le_of_not_lt
      exact fun h=>empty ((shortBlockSmall% RamseyC9.Graph.edge_count_zero_of_order_lt_two) G h)
    by_cases size : n=2
    · have small : (RamseyC9.edgePairs n).length≤1 := by rw [size];decide
      have e : G.edgeCount≤(RamseyC9.edgePairs n).length := List.countP_le_length
      have pay : 1≤base 0*(n-1) := by rw [size];decide
      omega
    by_cases connected : G.IsTwoConnected
    · exact localBound G room mark free connected short avoid noFour noSeven
    obtain ⟨S⟩ := (shortBlockSmall% RamseyC9.Graph.exists_vertex_split) G (by omega) connected
    let left := (shortBlockSmall% RamseyC9.Graph.VertexSplit.left) S
    let right := (shortBlockSmall% RamseyC9.Graph.VertexSplit.right) S
    let A := (shortBlockSmall% RamseyC9.VertexSubset.select) left
    let B := (shortBlockSmall% RamseyC9.VertexSubset.select) right
    obtain ⟨_,_,someRight⟩ := ((shortBlockSmall% RamseyC9.Graph.VertexSplit.right_only) S)
    obtain ⟨_,_,someLeft⟩ := ((shortBlockSmall% RamseyC9.Graph.VertexSplit.left_only) S)
    have aSmall : A.order<n := (shortBlockSmall% RamseyC9.VertexSubset.select_order_lt) left someRight
    have bSmall : B.order<n := (shortBlockSmall% RamseyC9.VertexSubset.select_order_lt) right someLeft
    have aPos : 0<A.order := (shortBlockSmall% RamseyC9.VertexSubset.select_order_pos) left
      ((shortBlockSmall% RamseyC9.Graph.VertexSplit.left_joint) S)
    have bPos : 0<B.order := (shortBlockSmall% RamseyC9.VertexSubset.select_order_pos) right
      ((shortBlockSmall% RamseyC9.Graph.VertexSplit.right_joint) S)
    have recuse (D : RamseyC9.VertexSubset n) (smaller : D.order<n) :
        (G.induced D.vertex).edgeCount≤base 0*(D.order-1)+
          charge 0*((light (mark∘D.vertex)).card-1) := by
      apply ih D.order smaller (G.induced D.vertex) (by omega) (mark∘D.vertex)
      · rintro k large x y hx hy ⟨P⟩
        exact free k large (D.vertex x) (D.vertex y) hx hy ⟨⟨D.vertex∘P.vertex,
          D.injective.comp P.injective,congrArg D.vertex P.first,congrArg D.vertex P.last,P.consecutive⟩⟩
      · rintro ⟨k,long,w,once,edges⟩
        exact short ⟨k,long,D.vertex∘w,D.injective.comp once,edges⟩
      · rintro ⟨w,inj,edges⟩
        apply avoid
        refine ⟨D.vertex∘w,D.injective.comp inj,?_⟩
        intro i j step
        have edge : (relation (C13ColourBlockFrontier.booleanView (G.induced D.vertex))).Adj (w i) (w j) :=
          edges i j step
        rw [C13ColourBlockFrontier.relation_view] at edge
        have physical : (relation (C13ColourBlockFrontier.booleanView G)).Adj (D.vertex (w i)) (D.vertex (w j)) := by
          rw [C13ColourBlockFrontier.relation_view]
          exact edge
        exact physical
      · rintro ⟨f,e⟩
        exact noFour ⟨f.trans ⟨D.vertex,D.injective⟩,e⟩
      rintro ⟨f,e⟩
      exact noSeven ⟨f.trans ⟨D.vertex,D.injective⟩,e⟩
    have l := recuse A aSmall
    have r := recuse B bSmall
    have mL := (smallPull%) mark ⟨A.vertex,A.injective⟩ left
      ((shortBlockSmall% RamseyC9.VertexSubset.select_mem) left)
      (fun _ hx=>(shortBlockSmall% RamseyC9.VertexSubset.select_surj) left hx)
    have mR := (smallPull%) mark ⟨B.vertex,B.injective⟩ right
      ((shortBlockSmall% RamseyC9.VertexSubset.select_mem) right)
      (fun _ hx=>(shortBlockSmall% RamseyC9.VertexSubset.select_surj) right hx)
    have lSize := congrArg Finset.card mL
    have rSize := congrArg Finset.card mR
    rw [Finset.card_map] at lSize rSize
    change (light (mark∘A.vertex)).card=_ at lSize
    change (light (mark∘B.vertex)).card=_ at rSize
    rw [lSize] at l
    rw [rSize] at r
    let L := (light mark).filter left
    let R := (light mark).filter right
    have lRoom : L.card≤(light mark).card := Finset.card_le_card (Finset.filter_subset _ _)
    have rRoom : R.card≤(light mark).card := Finset.card_le_card (Finset.filter_subset _ _)
    have all : L∪R⊆light mark := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have intersect : (L∩R).card≤1 := by
      have sub : L∩R⊆{(shortBlockSmall% RamseyC9.Graph.VertexSplit.joint) S} := by
        intro x hx
        obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_singleton.mpr (((shortBlockSmall% RamseyC9.Graph.VertexSplit.overlap) S) x
          (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2)
      exact (Finset.card_le_card sub).trans (by simp)
    have counts := Finset.card_union_add_card_inter L R
    have capUnion := Finset.card_le_card all
    have pay : (L.card-1)+(R.card-1)≤(light mark).card-1 := by omega
    have sizeSum := (shortBlockSmall% RamseyC9.Graph.VertexSplit.side_orders) S
    change A.order+B.order=n+1 at sizeSum
    have edges := (shortBlockSmall% RamseyC9.Graph.VertexSplit.edge_count) S
    change G.edgeCount=(G.induced A.vertex).edgeCount+(G.induced B.vertex).edgeCount at edges
    change _≤base 0*(A.order-1)+charge 0*(L.card-1) at l
    change _≤base 0*(B.order-1)+charge 0*(R.card-1) at r
    have core : base 0*(A.order-1)+base 0*(B.order-1)=base 0*(n-1) := by
      rw [←Nat.mul_add,show A.order-1+(B.order-1)=n-1 by omega]
    have mult := Nat.mul_le_mul_left (charge 0) pay
    rw [Nat.mul_add] at mult
    omega

theorem recruit {n : Nat} (G : Graph n) (size : n=32)
    (dense : 231≤G.edgeCount)
    (connected : (relation G).IsTwoConnected) (avoid : ¬G.ContainsCycle 13)
    (f : Fin (clique 0) ↪ Fin n) (complete : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (maximal : ¬∃ q : Fin (clique 0+1) ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true)
    (noSeven : ¬∃ q : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true) :
    ∃ M : Shortest G f (threshold 0),11≤M.length := by
  classical
  have equations : threshold 0+clique 0=12 := by unfold threshold base clique;omega
  have carry : ∃ k,threshold 0≤k ∧ Nonempty (Route G f k) := by
    by_contra missing
    let K := cliqueSet f
    let R := Kᶜ
    let label := exteriorEmbedding R
    let J := inducedExterior G R
    let F := relation J
    let isMark (i : Fin R.card) : Prop := 2≤(attachments G f (label i)).card
    let L := R.filter (fun x=>¬2≤(attachments G f x).card)
    have kSize : K.card=clique 0 := by simp [K,cliqueSet]
    have rSize : R.card=n-clique 0 := by simp [R,Finset.card_compl,kSize]
    have rExact : R.card=29 := rSize.trans (by rw [size];decide)
    have rRoom : R.card≤29 := by omega
    have out (x : Fin n) (hx : x∈R) : x∉Set.range f := by simpa [R,K,in_clique] using hx
    have phys (i : Fin R.card) : label i∈R := (R.equivFin.symm i).property
    have free : Free F isMark 0 := by
      rintro k big x y hx hy ⟨P⟩
      have atY : 0<(attachments G f (label y)).card := by change 2≤(attachments G f (label y)).card at hy;omega
      obtain ⟨u,v,ne,first,last⟩ := distinct_labels hx atY
      let path : (relation G).SimplePath k (label x) (label y) := ⟨label∘P.vertex,label.injective.comp P.injective,
        congrArg label P.first,congrArg label P.last,P.consecutive⟩
      exact missing ⟨k,big,⟨⟨label x,label y,u,v,ne,first,last,path,fun i=>out _ (phys (P.vertex i))⟩⟩⟩
    have short : ¬F.HasCycleAtLeast (2*base 0+5) := by
      rintro ⟨k,big,w,once,edges⟩
      let Q : C12RostaFrame.Rim G k := ⟨⟨label∘w,label.injective.comp once⟩,fun i j step=>by
        have next : RamseyC9.cycleStep i 1=j := Fin.ext step.symm
        have e := edges i
        rw [next] at e
        exact e⟩
      have apart : Disjoint (Set.range Q.vertices) (Set.range f) := Set.disjoint_left.mpr (by
        rintro _ ⟨i,rfl⟩ touch
        exact out _ (phys (w i)) touch)
      exact missing (C13CliqueCycleRoutes.route G f (by unfold clique;omega) connected Q
        (by change 17≤k at big;omega) (by unfold threshold;omega) apart)
    have still : ¬(C13ColourBlockFrontier.booleanView F).ContainsCycle 13 := by
      rintro ⟨w,once,edges⟩
      apply avoid
      refine ⟨label∘w,label.injective.comp once,?_⟩
      intro i j step
      have edge : (relation (C13ColourBlockFrontier.booleanView F)).Adj _ _ := edges i j step
      rw [C13ColourBlockFrontier.relation_view] at edge
      exact edge
    have few : ¬∃ q : Fin 7 ↪ Fin R.card,∀ i j,i≠j→F.Adj (q i) (q j) := by
      rintro ⟨q,edges⟩
      exact noSeven ⟨q.trans label,edges⟩
    have eF : F.edgeCount=G.edgeCountIn R.toList := (edge_count _).trans ((oldExteriorEdges%) G R)
    have labels : (light isMark).map label=L := by
      ext x
      simp only [light,C13CliqueSixWeightedBlocks.light,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,L]
      refine ⟨?_,fun ⟨xR,hx⟩=>?_⟩
      · rintro ⟨i,property,e⟩
        exact ⟨e ▸ phys i,by simpa only [isMark,e] using property⟩
      let i := R.equivFin ⟨x,xR⟩
      have e : label i=x := congrArg Subtype.val (R.equivFin.symm_apply_apply ⟨x,xR⟩)
      exact ⟨i,by simpa only [isMark,e] using hx,e⟩
    have lEq : (light isMark).card=L.card := (Finset.card_map label).symm.trans (congrArg Finset.card labels)
    have noFour : ¬∃ q : Fin 4 ↪ Fin R.card,∀ i j,i≠j→F.Adj (q i) (q j) := by
      rintro ⟨q,edges⟩
      exact maximal ⟨q.trans label,edges⟩
    have remain := bill F rRoom isMark free short still noFour few
    rw [eF,lEq] at remain
    have first (x : Fin n) (hx : x∈R) :
        (attachments G f x).card+(if ¬2≤(attachments G f x).card then charge 0 else 0)≤clique 0-1 := by
      have limit := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment) G f complete maximal (out x hx)
      have eq : charge 0+1=clique 0-1 := by unfold charge clique;omega
      split <;> omega
    have cap := Finset.sum_le_sum (s:=R) first
    rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_comm L.card,Nat.mul_comm R.card] at cap
    change (∑ x∈R,(attachments G f x).card)+charge 0*L.card≤(clique 0-1)*R.card at cap
    have kEdges := edges_cap G K
    rw [kSize] at kEdges
    have apart : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
    have full := (liveEdgeSplit%) G K R apart
    rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R,clique_cut G f R] at full
    have total : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
      rw [←Graph.edgeCountIn_finRange]
      exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
    rw [total] at full
    rw [rExact] at remain cap
    have edgesSmall : G.edgeCountIn K.toList≤3 := kEdges.trans (by decide +kernel)
    simp only [show base 0=6 by decide,show charge 0=1 by decide,Nat.one_mul] at remain cap
    change G.edgeCountIn R.toList≤168+(L.card-1) at remain
    change (∑ x∈R,(attachments G f x).card)+L.card≤58 at cap
    clear * - dense full edgesSmall cap remain
    omega
  obtain ⟨M⟩ := C13CliqueRestrictedEar.recruit G f carry
  refine ⟨M,?_⟩
  by_contra! brief
  have lower := M.above
  exact avoid (forbidden_length G f complete (by omega) (by omega) M.route)

#print axioms recruit
end Erdos556External.C13Order47TriangleElevenExteriorReturn

