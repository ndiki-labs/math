module
import all Erdos556External.ActualCoreComponents
import all Erdos556External.LayerRoutes
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Christian Hissibini, private. Common geometry of vertex separators:
component partitions, retained paths and two distinct links. -/
namespace Erdos556External.SeparatorGeometry

open SimpleGraph Erdos556.OddWindows LayerRoutes
set_option autoImplicit false
universe u

structure ComponentCut {V : Type u} (G : SimpleGraph V) (vertices : List V) where
  first : List V
  middle : List V
  last : List V
  removed : List V
  cover : (first++removed++(middle++last)).Perm vertices
  first_some : first≠[]
  middle_some : middle≠[]
  last_some : last≠[]
  first_middle : ∀ x∈first,∀ y∈middle,¬G.Adj x y
  first_last : ∀ x∈first,∀ y∈last,¬G.Adj x y
  middle_last : ∀ x∈middle,∀ y∈last,¬G.Adj x y

theorem recruit {V : Type u} [Fintype V] (G : SimpleGraph V)
    (vertices : List V) (distinct : vertices.Nodup) (complete : ∀ x,x∈vertices)
    (removed : Set V) (a b c : (G.induce removedᶜ).ConnectedComponent)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ cut : ComponentCut G vertices,cut.removed.length≤removed.ncard := by
  classical
  let H := G.induce removedᶜ
  let S := vertices.filter fun x => decide (x∈removed)
  let rest := vertices.filter fun x => !decide (x∈removed)
  let belongs (C : H.ConnectedComponent) (x : V) : Prop :=
    ∃ hx : x∉removed,H.connectedComponentMk ⟨x,hx⟩=C
  let A := rest.filter fun x => decide (belongs a x)
  let remainder := rest.filter fun x => !decide (belongs a x)
  let B := remainder.filter fun x => decide (belongs b x)
  let C := remainder.filter fun x => !decide (belongs b x)
  have outside (x : V) (hx : x∈rest) : x∉removed := by simpa [rest] using (List.mem_filter.1 hx).2
  have Aform {x : V} (hx : x∈A) : x∈rest ∧ belongs a x := by
    simpa [A,List.mem_filter] using hx
  have Rform {x : V} (hx : x∈remainder) : x∈rest ∧ ¬belongs a x := by
    simpa [remainder,List.mem_filter] using hx
  have Bform {x : V} (hx : x∈B) : x∈remainder ∧ belongs b x := by
    simpa [B,List.mem_filter] using hx
  have Cform {x : V} (hx : x∈C) : x∈remainder ∧ ¬belongs b x := by
    simpa [C,List.mem_filter] using hx
  have unique {x : V} {I J : H.ConnectedComponent} (inI : belongs I x) (inJ : belongs J x) : I=J := by
    obtain ⟨_,first⟩ := inI
    obtain ⟨_,second⟩ := inJ
    exact first.symm.trans second
  have move {x y : V} {I : H.ConnectedComponent} (inI : belongs I x)
      (yOut : y∉removed) (edge : G.Adj x y) : belongs I y := by
    obtain ⟨xOut,first⟩ := inI
    have carried : H.Adj ⟨x,xOut⟩ ⟨y,yOut⟩ := edge
    exact ⟨yOut,(ConnectedComponent.connectedComponentMk_eq_of_adj carried).symm.trans first⟩
  have inhabitedSide (I : H.ConnectedComponent) : ∃ x∈rest,belongs I x := by
    obtain ⟨x⟩ := I.connected_toSimpleGraph.nonempty
    refine ⟨x.val.val,?_,⟨x.val.property,x.property⟩⟩
    apply List.mem_filter.mpr
    refine ⟨complete _,?_⟩
    rw [decide_eq_false (show x.val.val∉removed from x.val.property)]
    rfl
  have first : A≠[] := by
    obtain ⟨x,inRest,component⟩ := inhabitedSide a
    have placed : x∈A := by simp [A,inRest,component]
    exact List.ne_nil_of_mem placed
  have middle : B≠[] := by
    obtain ⟨x,inRest,component⟩ := inhabitedSide b
    have notFirst : ¬ belongs a x := fun first => ab (unique first component)
    have placed : x∈B := by simp [B,remainder,inRest,component,notFirst]
    exact List.ne_nil_of_mem placed
  have last : C≠[] := by
    obtain ⟨x,inRest,component⟩ := inhabitedSide c
    have notFirst : ¬ belongs a x := fun first => ac (unique first component)
    have notMiddle : ¬ belongs b x := fun second => bc (unique second component)
    have placed : x∈C := by simp [C,remainder,inRest,notFirst,notMiddle]
    exact List.ne_nil_of_mem placed
  have partition : (A++S++(B++C)).Perm vertices := by
    have inner : (B++C).Perm remainder := List.filter_append_perm _ _
    have outer : (A++remainder).Perm rest := List.filter_append_perm _ _
    have combined : (A++(B++C)).Perm rest := (inner.append_left A).trans outer
    have moveS : (A++S++(B++C)).Perm (S++(A++(B++C))) := by
      have h : (A++S).Perm (S++A) := List.perm_append_comm
      simpa only [List.append_assoc] using h.append_right (B++C)
    exact moveS.trans ((combined.append_left S).trans (List.filter_append_perm _ _))
  have firstMiddle {x : V} (hx : x∈A) {y : V} (hy : y∈B) (edge : G.Adj x y) : False := by
    have yData := Rform (Bform hy).1
    exact yData.2 (move (Aform hx).2 (outside y yData.1) edge)
  have firstLast {x : V} (hx : x∈A) {y : V} (hy : y∈C) (edge : G.Adj x y) : False := by
    have yData := Rform (Cform hy).1
    exact yData.2 (move (Aform hx).2 (outside y yData.1) edge)
  have middleLast {x : V} (hx : x∈B) {y : V} (hy : y∈C) (edge : G.Adj x y) : False := by
    have yData := Cform hy
    exact yData.2 (move (Bform hx).2 (outside y (Rform yData.1).1) edge)
  let cut : ComponentCut G vertices :=
    ⟨A,B,C,S,partition,first,middle,last,fun _ hx _ hy e => firstMiddle hx hy e,
      fun _ hx _ hy e => firstLast hx hy e,fun _ hx _ hy e => middleLast hx hy e⟩
  have subset : (S.toFinset : Set V) ⊆ removed := by
    intro x hx
    have counted := (List.mem_filter.1 (List.mem_toFinset.1 hx)).2
    exact of_decide_eq_true counted
  have count := Set.ncard_le_ncard subset
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup (distinct.filter _)] at count
  exact ⟨cut,count⟩

theorem component_of_side {V : Type u} [Finite V] (G : SimpleGraph V)
    (D : Set V) (C E : (G.induce Dᶜ).ConnectedComponent) (different : C≠E)
    (Q : Set C) (stock : Q.ncard<Nat.card C)
    (noThree : ∀ S : Set V,S.ncard≤D.ncard+Q.ncard →
      ∀ a b c : (G.induce Sᶜ).ConnectedComponent,a≠b → a≠c → b≠c → False) :
    (C.toSimpleGraph.induce Qᶜ).Connected := by
  classical
  let H := G.induce Dᶜ
  let host : C → V := fun x => x.val.val
  have injective : Function.Injective host := fun _ _ h => Subtype.ext (Subtype.ext h)
  let S := D ∪ host '' Q
  let J := G.induce Sᶜ
  let L := C.toSimpleGraph.induce Qᶜ
  have room : Q.ncard<(Set.univ : Set C).ncard := by simpa only [Set.ncard_univ] using stock
  obtain ⟨initial,_,outside⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard room
  have inhabited : Nonempty ↥(Qᶜ) := ⟨⟨initial,outside⟩⟩
  have bound : S.ncard≤D.ncard+Q.ncard := by
    have image : (host '' Q).ncard=Q.ncard := Set.ncard_image_of_injective Q injective
    simpa only [S,image] using Set.ncard_union_le D (host '' Q)
  let forget : J →g H :=
    { toFun := fun z => ⟨z.val,fun h => z.property (Or.inl h)⟩
      map_rel' := fun h => h }
  let includeSide : L →g J :=
    { toFun := fun x => ⟨host x.val,by
        rintro (removed|⟨q,hq,equality⟩)
        · exact x.val.val.property removed
        · exact x.property ((injective equality) ▸ hq)⟩
      map_rel' := fun h => h }
  have retained (x : ↥(Qᶜ)) : H.connectedComponentMk (forget (includeSide x))=C :=
    x.val.property
  obtain ⟨e⟩ := E.connected_toSimpleGraph.nonempty
  have eOutside : e.val.val∉S := by
    rintro (removed|⟨q,_,same⟩)
    · exact e.val.property removed
    · have equality : q.val=e.val := Subtype.ext same
      have qSide : H.connectedComponentMk e.val=C := equality ▸ q.property
      exact different (qSide.symm.trans e.property)
  let z : ↥(Sᶜ) := ⟨e.val.val,eOutside⟩
  have other : H.connectedComponentMk (forget z)=E := e.property
  have stay (x y : ↥(Qᶜ)) (reach : J.Reachable (includeSide x) (includeSide y)) :
      L.Reachable x y := by
    obtain ⟨walk⟩ := reach
    let T : Set ↥(Sᶜ) := fun v => H.connectedComponentMk (forget v)=C
    have all (v : ↥(Sᶜ)) (visit : v∈walk.support) : v∈T := by
      have initialSegment := (walk.takeUntil v visit).reachable.map forget
      exact (ConnectedComponent.sound initialSegment).symm.trans (retained x)
    let inside : (J.induce T) →g L :=
      { toFun := fun v =>
          let q : C := ⟨forget v.val,v.property⟩
          ⟨q,fun lost => v.val.property (Or.inr ⟨q,lost,rfl⟩)⟩
        map_rel' := fun h => h }
    exact ((walk.induce T all).map inside).reachable
  refine { preconnected := ?_, nonempty := inhabited }
  intro x y
  by_contra disconnected
  let a := J.connectedComponentMk (includeSide x)
  let b := J.connectedComponentMk (includeSide y)
  let c := J.connectedComponentMk z
  have ab : a≠b := fun equal => disconnected (stay x y (ConnectedComponent.exact equal))
  have sep (v : ↥(Qᶜ)) : J.connectedComponentMk (includeSide v)≠c := by
    intro equal
    have path := (ConnectedComponent.exact equal).map forget
    exact different ((retained v).symm.trans ((ConnectedComponent.sound path).trans other))
  exact noThree S bound a b c ab (sep x) (sep y)

theorem component_degree_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    (D : Set V) (C : (G.induce Dᶜ).ConnectedComponent) (v : C) :
    TwoPathExtension.degree G.Adj v.val.val ≤
      @TwoPathExtension.degree C (Fintype.ofFinite C) C.toSimpleGraph.Adj v+D.ncard := by
  classical
  letI : Fintype C := Fintype.ofFinite C
  let H := G.induce Dᶜ
  let E : {w : ↥(Dᶜ) // H.Adj v.val w} ≃ {w : C // C.toSimpleGraph.Adj v w} :=
    { toFun := fun w => ⟨⟨w.val,(C.mem_supp_congr_adj w.property).1 v.property⟩,w.property⟩
      invFun := fun w => ⟨w.val.val,w.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq := Fintype.card_congr E
  change TwoPathExtension.degree H.Adj v.val=TwoPathExtension.degree C.toSimpleGraph.Adj v at eq
  exact (ActualCoreComponents.degree_after_deletion G D v.val).trans (by rw [eq])

theorem degree_below_order {V : Type u} [Finite V] (G : SimpleGraph V) (v : V) :
    @TwoPathExtension.degree V (Fintype.ofFinite V) G.Adj v<Nat.card V := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card,TwoPathExtension.degree]
  change Fintype.card (G.neighborSet v)<Fintype.card V
  rw [card_neighborSet_eq_degree]
  exact G.degree_lt_card_verts v

theorem closed_side {V : Type u} {G : SimpleGraph V} (connected : G.Connected)
    (U : Set V) {x : V} (first : x∈U)
    (stable : ∀ {v w},v∈U → G.Adj v w → w∈U) (y : V) : y∈U := by
  have visit := (G.reachable_iff_reflTransGen x y).1 (connected x y)
  induction visit with
  | refl => exact first
  | tail _ edge ih => exact stable ih edge

/-- The core and the side use the same vertices and the same adjacency. -/
abbrev Contact {V : Type u} {G : SimpleGraph V} {D : Set V}
    (C : (G.induce Dᶜ).ConnectedComponent) (s : D) (a : C) : Prop :=
  G.Adj s.val a.val.val

theorem meets_minimum_cut {V : Type u} [Finite V] (G : SimpleGraph V)
    (D : Set V) (C E : (G.induce Dᶜ).ConnectedComponent) (different : C≠E)
    (minimal : ∀ Q : Set V,Q.ncard<D.ncard → (G.induce Qᶜ).Connected)
    (s : D) : ∃ a : C,Contact C s a := by
  classical
  by_contra absent
  let H := G.induce Dᶜ
  let Q := D \ {s.val}
  have retains : Q ⊂ D := by
    apply Set.ssubset_iff_subset_ne.2 ⟨Set.sdiff_subset,?_⟩
    intro equal
    have h : s.val∈Q := by
      change s.val∈D \ {s.val}
      rw [equal]
      exact s.property
    exact h.2 (Set.mem_singleton _)
  have connected := minimal Q (Set.ncard_lt_ncard retains)
  let J := G.induce Qᶜ
  let U : Set ↥(Qᶜ) := {v | ∃ hv : v.val∉D,(⟨v.val,hv⟩ : ↥(Dᶜ))∈C.supp}
  obtain ⟨a⟩ := C.connected_toSimpleGraph.nonempty
  obtain ⟨b⟩ := E.connected_toSimpleGraph.nonempty
  let x : ↥(Qᶜ) := ⟨a.val.val,fun h => a.val.property h.1⟩
  let y : ↥(Qᶜ) := ⟨b.val.val,fun h => b.val.property h.1⟩
  have xU : x∈U := ⟨a.val.property,a.property⟩
  have stable {v w : ↥(Qᶜ)} (visit : v∈U) (edge : J.Adj v w) : w∈U := by
    obtain ⟨outside,side⟩ := visit
    have actual : G.Adj v.val w.val := edge
    by_cases inD : w.val∈D
    · have same : w.val=s.val := by
        by_contra unequal
        exact w.property ⟨inD,unequal⟩
      have incoming : G.Adj s.val v.val := by simpa only [same] using actual.symm
      exact False.elim (absent ⟨⟨⟨v.val,outside⟩,side⟩,incoming⟩)
    have carried : H.Adj ⟨v.val,outside⟩ ⟨w.val,inD⟩ := actual
    exact ⟨inD,(C.mem_supp_congr_adj carried).1 side⟩
  obtain ⟨_,position⟩ := closed_side connected U xU stable y
  exact different (position.symm.trans b.property)

theorem contacts_avoid_one {V : Type u} [Finite V] (G : SimpleGraph V)
    (D : Set V) (C E : (G.induce Dᶜ).ConnectedComponent) (different : C≠E)
    (stock : 2≤Nat.card C)
    (connected : ∀ Q : Set V,Q.ncard≤1 → (G.induce Qᶜ).Connected)
    (a : C) : ∃ s : D,∃ b : C,b≠a ∧ Contact C s b := by
  classical
  by_contra absent
  let H := G.induce Dᶜ
  let Q : Set V := {a.val.val}
  let J := G.induce Qᶜ
  let U : Set ↥(Qᶜ) := {v | ∃ hv : v.val∉D,(⟨v.val,hv⟩ : ↥(Dᶜ))∈C.supp}
  have room : ({a} : Set C).ncard<(Set.univ : Set C).ncard := by
    simp only [Set.ncard_singleton,Set.ncard_univ]
    omega
  obtain ⟨b,_,other⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard room
  have still : b.val.val∉Q := by
    intro equal
    have same : b=a := Subtype.ext (Subtype.ext (Set.mem_singleton_iff.1 equal))
    exact other (Set.mem_singleton_iff.2 same)
  obtain ⟨e⟩ := E.connected_toSimpleGraph.nonempty
  have eOutside : e.val.val∉Q := by
    intro equal
    have same : e.val=a.val := Subtype.ext (Set.mem_singleton_iff.1 equal)
    exact different (a.property.symm.trans (same ▸ e.property))
  let x : ↥(Qᶜ) := ⟨b.val.val,still⟩
  let y : ↥(Qᶜ) := ⟨e.val.val,eOutside⟩
  have xU : x∈U := ⟨b.val.property,b.property⟩
  have stable {v w : ↥(Qᶜ)} (visit : v∈U) (edge : J.Adj v w) : w∈U := by
    obtain ⟨outside,side⟩ := visit
    let c : C := ⟨⟨v.val,outside⟩,side⟩
    have actual : G.Adj v.val w.val := edge
    by_cases inD : w.val∈D
    · have different : c≠a := fun equal =>
        v.property (Set.mem_singleton_iff.2 (congrArg (fun x : C => x.val.val) equal))
      exact False.elim (absent ⟨⟨w.val,inD⟩,c,different,actual.symm⟩)
    have carried : H.Adj ⟨v.val,outside⟩ ⟨w.val,inD⟩ := actual
    exact ⟨inD,(C.mem_supp_congr_adj carried).1 side⟩
  have adjacent := connected Q (by simp [Q])
  obtain ⟨_,position⟩ := closed_side adjacent U xU stable y
  exact different (position.symm.trans e.property)

def Separated {S A : Type*} (L : S → A → Prop) (s t : S) : Prop :=
  ∃ a b,L s a ∧ L t b ∧ a≠b

private theorem concentration {S A : Type*} {L : S → A → Prop}
    (contacts : ∀ s,∃ a,L s a) {s t : S} (deny : ¬Separated L s t) :
    ∃ x,(∀ a,L s a → a=x) ∧ (∀ a,L t a → a=x) := by
  obtain ⟨x,left⟩ := contacts s
  obtain ⟨y,right⟩ := contacts t
  have same : x=y := by
    by_contra unequal
    exact deny ⟨x,y,left,right,unequal⟩
  refine ⟨x,?_,?_⟩
  · intro a edge
    by_contra distinct
    exact deny ⟨a,y,edge,right,fun h => distinct (h.trans same.symm)⟩
  · intro b edge
    by_contra distinct
    exact deny ⟨x,b,left,edge,Ne.symm distinct⟩

theorem pair_on_both_sides {S A B : Type*} (L : S → A → Prop) (R : S → B → Prop)
    (seps : ∃ s t : S,s≠t) (left : ∀ s,∃ a,L s a) (right : ∀ s,∃ b,R s b)
    (leftAvoid : ∀ a,∃ s b,b≠a ∧ L s b)
    (rightAvoid : ∀ a,∃ s b,b≠a ∧ R s b) :
    ∃ s t,s≠t ∧ Separated L s t ∧ Separated R s t := by
  classical
  obtain ⟨s₀,t₀,distinct⟩ := seps
  have leftPair : ∃ s t,s≠t ∧ Separated L s t := by
    by_contra absent
    have forbid (s t : S) (ne : s≠t) : ¬Separated L s t := fun h => absent ⟨s,t,ne,h⟩
    obtain ⟨a,ruleS,_⟩ := concentration left (forbid s₀ t₀ distinct)
    obtain ⟨u,b,other,edge⟩ := leftAvoid a
    by_cases same : u=s₀
    · exact other (ruleS b (same ▸ edge))
    obtain ⟨q,atS,atU⟩ := concentration left (forbid s₀ u (Ne.symm same))
    obtain ⟨p,pEdge⟩ := left s₀
    exact other ((atU b edge).trans ((atS p pEdge).symm.trans (ruleS p pEdge)))
  obtain ⟨s,t,ne,separated⟩ := leftPair
  by_contra missing
  have rule (u v : S) (apart : u≠v) (ok : Separated L u v) :
      ∃ b,(∀ x,R u x → x=b) ∧ (∀ x,R v x → x=b) :=
    concentration right (fun h => missing ⟨u,v,apart,ok,h⟩)
  obtain ⟨b,ruleS,ruleT⟩ := rule s t ne separated
  obtain ⟨u,x,other,edge⟩ := rightAvoid b
  by_cases us : u=s
  · exact other (ruleS x (us ▸ edge))
  by_cases ut : u=t
  · exact other (ruleT x (ut ▸ edge))
  by_cases withS : Separated L s u
  · obtain ⟨q,atS,atU⟩ := rule s u (Ne.symm us) withS
    obtain ⟨p,pEdge⟩ := right s
    exact other ((atU x edge).trans ((atS p pEdge).symm.trans (ruleS p pEdge)))
  by_cases withT : Separated L u t
  · obtain ⟨q,atU,atT⟩ := rule u t ut withT
    obtain ⟨p,pEdge⟩ := right t
    exact other ((atU x edge).trans ((atT p pEdge).symm.trans (ruleT p pEdge)))
  obtain ⟨a,atS,atU⟩ := concentration left withS
  obtain ⟨a',atU',atT⟩ := concentration left withT
  obtain ⟨p,pEdge⟩ := left u
  obtain ⟨v,w,edgeS,edgeT,apart⟩ := separated
  exact apart ((atS v edgeS).trans ((atU p pEdge).symm.trans
    ((atU' p pEdge).trans (atT w edgeT).symm)))

structure ComponentPath {V : Type u} (G : SimpleGraph V) (q : Nat) (a b : V) where
  path : Path G.Adj (q+1)
  starts : path.vertex ⟨0,by omega⟩=a
  ends : path.vertex ⟨q,by omega⟩=b

def componentRoute {V : Type u} {G : SimpleGraph V} {D : Set V}
    {C : (G.induce Dᶜ).ConnectedComponent} {q : Nat} {a b : C}
    (p : ComponentPath C.toSimpleGraph q a b) :
    Route G.Adj (List.ofFn (fun i => (p.path.vertex i).val.val)) q a.val.val b.val.val :=
  ⟨⟨fun i => (p.path.vertex i).val.val,
      fun _ _ same => p.path.injective (Subtype.ext (Subtype.ext same)),fun i => p.path.step i⟩,
    congrArg (fun v : C => v.val.val) p.starts,congrArg (fun v : C => v.val.val) p.ends,
    fun i => List.mem_ofFn.2 ⟨i,rfl⟩⟩

theorem side_witness {V : Type u} {G : SimpleGraph V} {D : Set V}
    {C : (G.induce Dᶜ).ConnectedComponent} {q : Nat} {a b : C}
    (p : ComponentPath C.toSimpleGraph q a b)
    {x : V} (hx : x∈List.ofFn (fun i => (p.path.vertex i).val.val)) :
    ∃ h : x∉D,(⟨x,h⟩ : ↥(Dᶜ))∈C.supp := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hx
  exact ⟨(p.path.vertex i).val.property,(p.path.vertex i).property⟩

#print axioms recruit
#print axioms component_of_side
#print axioms component_degree_bound
#print axioms meets_minimum_cut
#print axioms contacts_avoid_one
#print axioms pair_on_both_sides
#print axioms side_witness

end Erdos556External.SeparatorGeometry
