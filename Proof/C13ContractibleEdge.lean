module
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Christian Hissibini, private. The incident-edge selection in
Füredi–Kostochka–Luo–Verstraëte, §4.2. A farthest neighbour in the
deleted graph can be removed there without disconnecting it. -/
namespace Erdos556External.C13ContractibleEdge

open SimpleGraph
set_option autoImplicit false

private theorem stock {V : Type*} [Fintype V] (room : 4≤Fintype.card V)
    (x y : V) : ∃ z : V,z≠x ∧ z≠y := by
  classical
  by_contra! missing
  have sub : (Finset.univ : Finset V) ⊆ {x,y} := by
    intro z _
    by_cases hx : z=x
    · simp [hx]
    simp [missing z hx]
  have bound := Finset.card_le_card sub
  have pair : ({x,y} : Finset V).card≤2 := by
    calc
      ({x,y} : Finset V).card≤({y} : Finset V).card+1 := Finset.card_insert_le x {y}
      _=2 := by simp
  rw [Finset.card_univ] at bound
  omega

private theorem neighbour_avoiding {V : Type*} [Fintype V] (G : SimpleGraph V)
    (room : 4≤Fintype.card V) (x y : V) (different : x≠y)
    (connected : (G.induce ({y}ᶜ : Set V)).Connected) :
    ∃ w : V,w≠y ∧ G.Adj x w := by
  obtain ⟨z,zx,zy⟩ := stock room x y
  let H := G.induce ({y}ᶜ : Set V)
  let a : ↥({y}ᶜ : Set V) := ⟨x,different⟩
  let b : ↥({y}ᶜ : Set V) := ⟨z,zy⟩
  obtain ⟨p⟩ := connected a b
  have positive : 0<p.length := by
    by_contra! zero
    have equal := p.getVert_zero.symm.trans (by simpa only [show p.length=0 by omega] using p.getVert_length)
    exact zx (congrArg Subtype.val equal.symm)
  have step : H.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ positive
  rw [p.getVert_zero] at step
  exact ⟨(p.getVert 1).val,(p.getVert 1).property,step⟩

theorem exists_neighbour {V : Type*} [Fintype V] (G : SimpleGraph V)
    (room : 4≤Fintype.card V) (deletion : ∀ z,(G.induce ({z}ᶜ : Set V)).Connected)
    (x : V) :
    ∃ y : ↥({x}ᶜ : Set V),G.Adj x y.val ∧
      ((G.induce ({x}ᶜ : Set V)).induce ({y}ᶜ : Set ↥({x}ᶜ : Set V))).Connected := by
  classical
  let U := ↥({x}ᶜ : Set V)
  let H := G.induce ({x}ᶜ : Set V)
  have connected : H.Connected := deletion x
  obtain ⟨r⟩ := connected.nonempty
  let S : Finset U := Finset.univ.filter (fun z=>G.Adj x z.val)
  obtain ⟨v,vr,adj⟩ := neighbour_avoiding G room x r.val (fun eq=>r.property eq.symm) (deletion r.val)
  let t : U := ⟨v,fun eq=>G.irrefl (eq ▸ adj)⟩
  have tIn : t∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩
  obtain ⟨y,yIn,maximum⟩ := Finset.exists_max_image S (H.dist r) ⟨t,tIn⟩
  have tDifferent : r≠t := fun eq=>vr (congrArg Subtype.val eq.symm)
  have tFar : H.dist r t≠0 := dist_ne_zero_iff_ne_and_reachable.mpr ⟨tDifferent,connected r t⟩
  have yDifferent : r≠y := by
    intro same
    have enough := maximum t tIn
    rw [←same,dist_self] at enough
    omega
  let J := H.induce ({y}ᶜ : Set U)
  let root : ↥({y}ᶜ : Set U) := ⟨r,yDifferent⟩
  refine ⟨y,(Finset.mem_filter.mp yIn).2,?_⟩
  have inhabited : Nonempty ↥({y}ᶜ : Set U) := ⟨root⟩
  change J.Connected
  let : Nonempty ↥({y}ᶜ : Set U) := inhabited
  apply SimpleGraph.Connected.mk
  have fromRoot (z : ↥({y}ᶜ : Set U)) : J.Reachable root z := by
    let K := G.induce ({y.val}ᶜ : Set V)
    have KConnected : K.Connected := deletion y.val
    let zK : ↥({y.val}ᶜ : Set V) := ⟨z.val.val,fun eq=>z.property (Subtype.ext eq)⟩
    let xK : ↥({y.val}ᶜ : Set V) := ⟨x,fun eq=>y.property eq.symm⟩
    let lift (a : ↥({y.val}ᶜ : Set V)) (hx : a≠xK) : ↥({y}ᶜ : Set U) :=
      ⟨⟨a.val,fun eq=>hx (Subtype.ext eq)⟩,fun eq=>a.property (congrArg Subtype.val eq)⟩
    have before_x {a b : ↥({y.val}ᶜ : Set V)} (path : K.Walk a b) :
        ∀ (aFree : a≠xK),b=xK → ∃ w : ↥({y}ᶜ : Set U),
          G.Adj x w.val.val ∧ J.Reachable (lift a aFree) w := by
      induction path with
      | nil =>
        intro free same
        exact (free same).elim
      | @cons a v b edge tail ih =>
        intro aFree finish
        by_cases vx : v=xK
        · have hit : G.Adj a.val x := by
            change K.Adj a xK
            exact vx ▸ edge
          exact ⟨lift a aFree,hit.symm,SimpleGraph.Reachable.refl _⟩
        obtain ⟨w,link,next⟩ := ih vx finish
        have step : J.Adj (lift a aFree) (lift v vx) := edge
        exact ⟨w,link,step.reachable.trans next⟩
    obtain ⟨path⟩ := KConnected zK xK
    obtain ⟨wJ,link,tail⟩ := before_x path (fun eq=>z.val.property (congrArg Subtype.val eq)) rfl
    let w := wJ.val
    have wIn : w∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,link⟩
    have wy : w≠y := wJ.property
    obtain ⟨P,_,minimal⟩ := connected.exists_path_of_dist r w
    have avoid (v : U) (mem : v∈P.support) : v∈({y}ᶜ : Set U) := by
      intro same
      have member : y∈P.support := same ▸ mem
      obtain ⟨i,found,within⟩ := Walk.mem_support_iff_exists_getVert.mp member
      have before : i<P.length := lt_of_le_of_ne within (fun eq=>wy (by simpa only [eq,P.getVert_length] using found))
      have prefix_dist := length_eq_dist_of_subwalk minimal (P.isSubwalk_take i)
      rw [Walk.take_length,Nat.min_eq_left within,found] at prefix_dist
      have bound := maximum w wIn
      omega
    have head : J.Reachable root wJ := (P.induce _ avoid).reachable
    exact head.trans tail.symm
  intro a b
  exact (fromRoot a).symm.trans (fromRoot b)


/-- Collapse x onto y while keeping the labels of all other vertices. -/
def contracted {V : Type*} (G : SimpleGraph V) (x : V) (y : ↥({x}ᶜ : Set V)) :
    SimpleGraph ↥({x}ᶜ : Set V) where
  Adj a b := a≠b ∧
    (G.Adj a.val b.val ∨ (a=y ∧ G.Adj x b.val) ∨ (b=y ∧ G.Adj x a.val))
  symm := ⟨by
    rintro a b ⟨ne,h|h|h⟩
    · exact ⟨ne.symm,Or.inl h.symm⟩
    · exact ⟨ne.symm,Or.inr (Or.inr h)⟩
    exact ⟨ne.symm,Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

private noncomputable def collapse {V : Type*} (x : V) (y : ↥({x}ᶜ : Set V)) (a : V) :
    ↥({x}ᶜ : Set V) := by
  classical
  exact if h : a=x then y else ⟨a,h⟩

private theorem collapse_edge {V : Type*} (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) {a b : V} (h : G.Adj a b) :
    collapse x y a=collapse x y b ∨ (contracted G x y).Adj (collapse x y a) (collapse x y b) := by
  classical
  by_cases eq : collapse x y a=collapse x y b
  · exact Or.inl eq
  right
  refine ⟨eq,?_⟩
  by_cases ax : a=x
  · subst a
    have bx : b≠x := fun same=>G.irrefl (same ▸ h)
    exact Or.inr (Or.inl (by simpa [collapse,bx] using h))
  by_cases bx : b=x
  · subst b
    exact Or.inr (Or.inr (by simpa [collapse,ax] using h.symm))
  exact Or.inl (by simpa [collapse,ax,bx] using h)

private theorem reachable_image {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V→W) (step : ∀ {a b : V},G.Adj a b→f a=f b ∨ H.Adj (f a) (f b))
    {x y : V} (reach : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := reach
  induction p with
  | nil => exact Reachable.refl _
  | cons e _ ih =>
    rcases step e with eq|adj
    · exact eq.symm ▸ ih
    exact adj.reachable.trans ih

theorem preserves_deleted_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (room : 4≤Fintype.card V) (deletion : ∀ z,(G.induce ({z}ᶜ : Set V)).Connected)
    (x : V) (y : ↥({x}ᶜ : Set V))
    (safe : ((G.induce ({x}ᶜ : Set V)).induce ({y}ᶜ : Set ↥({x}ᶜ : Set V))).Connected) :
    ∀ z : ↥({x}ᶜ : Set V),((contracted G x y).induce ({z}ᶜ : Set ↥({x}ᶜ : Set V))).Connected := by
  classical
  let U := ↥({x}ᶜ : Set V)
  intro z
  by_cases removed : z=y
  · subst z
    have actual : (contracted G x y).induce ({y}ᶜ : Set U)=
        (G.induce ({x}ᶜ : Set V)).induce ({y}ᶜ : Set U) := by
      ext a b
      constructor
      · rintro ⟨_,h|⟨same,_⟩|⟨same,_⟩⟩
        · exact h
        · exact (a.property same).elim
        exact (b.property same).elim
      intro edge
      refine ⟨?_,Or.inl edge⟩
      intro eq
      have same : a.val.val=b.val.val := congrArg (fun v : U=>v.val) eq
      change G.Adj a.val.val b.val.val at edge
      exact G.irrefl (same ▸ edge)
    exact actual.symm ▸ safe
  let K := G.induce ({z.val}ᶜ : Set V)
  let J := (contracted G x y).induce ({z}ᶜ : Set U)
  let f (a : ↥({z.val}ᶜ : Set V)) : ↥({z}ᶜ : Set U) :=
    ⟨collapse x y a.val,by
      by_cases ax : a.val=x
      · simpa [collapse,ax] using Ne.symm removed
      intro eq
      apply a.property
      simpa [collapse,ax] using congrArg Subtype.val eq⟩
  obtain ⟨v,vx,vz⟩ := stock room x z.val
  let inhabited : Nonempty ↥({z}ᶜ : Set U) := ⟨f ⟨v,vz⟩⟩
  change J.Connected
  apply SimpleGraph.Connected.mk
  intro a b
  let back (v : ↥({z}ᶜ : Set U)) : ↥({z.val}ᶜ : Set V) :=
    ⟨v.val.val,fun eq=>v.property (Subtype.ext eq)⟩
  have restore (v : ↥({z}ᶜ : Set U)) : f (back v)=v := by
    apply Subtype.ext
    change collapse x y v.val.val=v.val
    have ne : v.val.val≠x := v.val.property
    unfold collapse
    rw [dif_neg ne]
  have link : K.Reachable (back a) (back b) := deletion z.val _ _
  have lifted : J.Reachable (f (back a)) (f (back b)) := reachable_image f (by
    intro u v edge
    rcases collapse_edge G x y edge with eq|link
    · exact Or.inl (Subtype.ext eq)
    exact Or.inr link) link
  simpa only [restore] using lifted

theorem exists_preserving_contraction {V : Type*} [Fintype V] (G : SimpleGraph V)
    (room : 4≤Fintype.card V) (deletion : ∀ z,(G.induce ({z}ᶜ : Set V)).Connected)
    (x : V) :
    ∃ y : ↥({x}ᶜ : Set V),G.Adj x y.val ∧
      ∀ z : ↥({x}ᶜ : Set V),((contracted G x y).induce ({z}ᶜ : Set ↥({x}ᶜ : Set V))).Connected := by
  obtain ⟨y,edge,safe⟩ := exists_neighbour G room deletion x
  exact ⟨y,edge,preserves_deleted_connected G room deletion x y safe⟩

#print axioms exists_preserving_contraction

end Erdos556External.C13ContractibleEdge
