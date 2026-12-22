module
import all C7EightRimComponents

/-! A complete four-vertex component and a five-vertex component missing
at most two edges supply paths of length three at prescribed endpoints. -/
namespace Erdos556External.C7DenseExteriorThreePaths

open C7EightRimContacts C7EightRimComponents SimpleGraph
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def middle (x y : Fin 5) : List (Fin 5) :=
  (List.finRange 5).filter (fun a=>a≠x ∧ a≠y)

private def next (x y : Fin 5) (i : Fin 3) : Fin 5 × Fin 5 :=
  ((middle x y).getD i.val 0,(middle x y).getD ((i.val+1)%3) 0)

private def layout (x y : Fin 5) (i : Fin 3) : List (Sym2 (Fin 5)) :=
  let (a,b) := next x y i
  [s(x,a),s(a,b),s(b,y)]

private theorem layout_simple : ∀ (x y : Fin 5),x≠y → ∀ i,
    [x,(next x y i).1,(next x y i).2,y].Nodup := by decide +kernel

private theorem layout_separate : ∀ (x y : Fin 5),x≠y →
    ∀ i j : Fin 3,i≠j→∀ e∈layout x y i,e∉layout x y j := by decide +kernel

private theorem layout_distinct : ∀ (x y : Fin 5),x≠y →
    ∀ i : Fin 3,∀ e∈layout x y i,¬e.IsDiag := by decide +kernel

private theorem make_path {V : Type} (T : SimpleGraph V)
    {x a b y : V} (labels : [x,a,b,y].Nodup)
    (xa : T.Adj x a) (ab : T.Adj a b) (byEdge : T.Adj b y) :
    ∃ P : T.Walk x y,P.IsPath ∧ P.length=3 := by
  let P : T.Walk x y := .cons xa (.cons ab (.cons byEdge .nil))
  exact ⟨P,(Walk.isPath_def P).mpr labels,rfl⟩

private theorem five (T : SimpleGraph (Fin 5)) (dense : 8≤T.edgeFinset.card)
    {x y : Fin 5} (different : x≠y) : ∃ P : T.Walk x y,P.IsPath ∧ P.length=3 := by
  classical
  let D := Tᶜ.edgeFinset
  have missing : T.edgeFinset.card+D.card=10 := by
    have total := Finset.card_union_add_card_inter T.edgeFinset Tᶜ.edgeFinset
    rw [←SimpleGraph.edgeFinset_sup,←SimpleGraph.edgeFinset_inf] at total
    simp only [←Set.ncard_coe_finset,coe_edgeFinset,sup_compl_eq_top,inf_compl_eq_bot] at total
    have topSize : (⊤ : SimpleGraph (Fin 5)).edgeSet.ncard=10 := by
      rw [←coe_edgeFinset,Set.ncard_coe_finset,card_edgeFinset_top_eq_card_choose_two]
      decide
    have botSize : (⊥ : SimpleGraph (Fin 5)).edgeSet.ncard=0 := by simp
    rw [topSize,botSize,Nat.add_zero] at total
    simpa [D,←Set.ncard_coe_finset,coe_edgeFinset] using total.symm
  have ready : ∃ i : Fin 3,∀ e∈layout x y i,e∈T.edgeFinset := by
    by_contra! failed
    choose f seen absent using failed
    have completion (i : Fin 3) : f i∈D := by
      have pair (a b : Fin 5) (eq : f i=s(a,b)) : f i∈D := by
        have off := layout_distinct x y different i _ (seen i)
        rw [eq] at off ⊢
        have different : a≠b := fun h=>off (Sym2.mk_isDiag_iff.mpr h)
        have missing : ¬T.Adj a b := by
          intro h
          apply absent i
          rw [eq]
          exact SimpleGraph.mem_edgeFinset.mpr ((T.mem_edgeSet).mpr h)
        apply SimpleGraph.mem_edgeFinset.mpr
        apply (Tᶜ.mem_edgeSet).mpr
        simp [SimpleGraph.compl_adj,missing,different]
      have present := seen i
      simp only [layout,List.mem_cons,List.mem_nil_iff,or_false] at present
      rcases present with eq|eq|eq <;> exact pair _ _ eq
    let embed (i : Fin 3) : D := ⟨f i,completion i⟩
    have injective : Function.Injective embed := by
      intro i j eq
      by_contra! ne
      have same : f i=f j := congrArg Subtype.val eq
      exact layout_separate x y different i j ne (f i) (seen i) (same.symm ▸ seen j)
    have need := Fintype.card_le_of_injective embed injective
    rw [Fintype.card_fin,Fintype.card_coe] at need
    omega
  obtain ⟨i,route⟩ := ready
  have given (a b : Fin 5) (h : s(a,b)∈layout x y i) : T.Adj a b :=
    T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp (route _ h))
  have xa : T.Adj x (next x y i).1 := given _ _ (by simp [layout])
  have ab : T.Adj (next x y i).1 (next x y i).2 := given _ _ (by simp [layout])
  have byEdge : T.Adj (next x y i).2 y := given _ _ (by simp [layout])
  exact make_path T (layout_simple x y different i) xa ab byEdge

private theorem four (T : SimpleGraph (Fin 4)) (dense : 6≤T.edgeFinset.card)
    {x y : Fin 4} (different : x≠y) : ∃ P : T.Walk x y,P.IsPath ∧ P.length=3 := by
  classical
  have incl : T.edgeFinset⊆(⊤ : SimpleGraph (Fin 4)).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  have topSize : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card=6 := by
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  have all := Finset.eq_of_subset_of_card_le incl (topSize ▸ dense)
  have linked {u v : Fin 4} (ne : u≠v) : T.Adj u v := by
    apply T.mem_edgeSet.mp
    apply mem_edgeFinset.mp
    rw [all]
    exact mem_edgeFinset.mpr ((⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mpr (by simpa using ne))
  have reserve : ∀ x y : Fin 4,x≠y → ∃ a b : Fin 4,[x,a,b,y].Nodup := by decide +kernel
  obtain ⟨a,b,labels⟩ := reserve x y different
  have fresh := List.nodup_cons.mp labels
  have later := List.nodup_cons.mp fresh.2
  have last := List.nodup_cons.mp later.2
  exact make_path T labels
    (linked (fun e=>fresh.1 (by simp [e])))
    (linked (fun e=>later.1 (by simp [e])))
    (linked (fun e=>last.1 (by simp [e])))

private theorem via_equiv {V : Type} [Fintype V] (T : SimpleGraph V) {n : Nat}
    (e : Fin n≃V) {k : Nat} (dense : k≤T.edgeFinset.card)
    (solve : ∀ (J : SimpleGraph (Fin n)),k≤J.edgeFinset.card →
      ∀ {x y : Fin n},x≠y → ∃ P : J.Walk x y,P.IsPath ∧ P.length=3)
    {a b : V} (distinct : a≠b) : ∃ P : T.Walk a b,P.IsPath ∧ P.length=3 := by
  classical
  let J := T.comap e
  let iso : J ≃g T := ⟨e,Iff.rfl⟩
  have same := Fintype.card_congr iso.mapEdgeSet
  rw [SimpleGraph.card_edgeSet,SimpleGraph.card_edgeSet] at same
  have distinct' : e.symm a≠e.symm b := fun h=>distinct (e.symm.injective h)
  obtain ⟨P,one,length⟩ := solve J (same.symm ▸ dense) distinct'
  let Q := P.map iso.toHom
  have simple : Q.IsPath := (Walk.isPath_map_iff_of_injective (f:=iso.toHom) e.injective).mpr one
  have ha : iso.toHom (e.symm a)=a := e.apply_symm_apply a
  have hb : iso.toHom (e.symm b)=b := e.apply_symm_apply b
  exact ⟨Q.copy ha hb,by simpa using simple,by simpa [Q] using length⟩

theorem for_component {G : RamseyC9.Graph 13} (C : Component G)
    (dense : ((vertices C).card=4 ∧ 6≤C.toSimpleGraph.edgeFinset.card) ∨
      ((vertices C).card=5 ∧ 8≤C.toSimpleGraph.edgeFinset.card)) : FullyJoined C := by
  classical
  intro u hu v hv distinct
  let T := C.toSimpleGraph
  have size := exact_size C
  have contains (x : Fin 5) (hx : x∈vertices C) : x∈C.supp := (Finset.mem_filter.mp hx).2
  let a : C.supp := ⟨u,contains u hu⟩
  let b : C.supp := ⟨v,contains v hv⟩
  have ne : a≠b := fun h=>distinct (congrArg Subtype.val h)
  have path : ∃ P : T.Walk a b,P.IsPath ∧ P.length=3 := by
    rcases dense with ⟨ord,stock⟩|⟨ord,stock⟩
    · exact via_equiv T (Fintype.equivOfCardEq ((Fintype.card_fin 4).trans (size.trans ord).symm))
        stock (fun J d _ _ h=>four J d h) ne
    exact via_equiv T (Fintype.equivOfCardEq ((Fintype.card_fin 5).trans (size.trans ord).symm))
      stock (fun J d _ _ h=>five J d h) ne
  obtain ⟨P,simple,length⟩ := path
  let includePath : T →g exterior G :=
    ⟨Subtype.val,fun {x y} e=>(C.toSimpleGraph_adj x.property y.property).mp e⟩
  exact ⟨P.map includePath,(Walk.isPath_map_iff_of_injective (f:=includePath) Subtype.val_injective).mpr simple,
    (Walk.length_map includePath P).trans length⟩

#print axioms for_component
end Erdos556External.C7DenseExteriorThreePaths
