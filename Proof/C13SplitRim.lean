module
import all C13BipartiteRim
import all C13RimTwoBlocks

/-! Christian Hissibini, private. A rim with two universal vertices
and two five-vertex cliques would give a two-cut with three components. -/
namespace Erdos556External.C13SplitRim

open SimpleGraph C13StabilityRecruitment C13RimGeometry
open C13RimClosureStructure C13RimTwoBlocks
open C13StabilitySeparator (AfterCut)
open scoped Classical
set_option autoImplicit false

def p (j : Fin 5) : Fin 12 := j.castAdd 7+1
def q (j : Fin 5) : Fin 12 := 6+p j

private theorem patterns : ∀ i j : Fin 12,C13RimTemplates.edge true i j=true →
    ((i=0 ∨ i=6) ∧ (j≠0 ∧ j≠6)) ∨ ((i≠0 ∧ i≠6) ∧ (j=0 ∨ j=6)) ∨
    (∃ u v : Fin 5,i=p u ∧ j=p v ∧ i≠j) ∨
    (∃ u v : Fin 5,i=q u ∧ j=q v ∧ i≠j) := by
  decide +kernel

private theorem positions : ∀ i : Fin 12,i=0 ∨ i=6 ∨ (∃ u,i=p u) ∨ (∃ v,i=q v) := by
  decide +kernel

private theorem p_unmarked (j : Fin 5) : p j≠0 ∧ p j≠6 := by
  exact (show ∀ j : Fin 5,p j≠0 ∧ p j≠6 by decide) j

private theorem q_unmarked (j : Fin 5) : q j≠0 ∧ q j≠6 := by
  exact (show ∀ j : Fin 5,q j≠0 ∧ q j≠6 by decide) j

structure View {V : Type} (G : SimpleGraph V) (R : Rim G) where
  label : Fin 12 ↪ V
  covers : Set.range label=Set.range R.vertex
  real : ∀ i j,C13RimTemplates.edge true i j=true → G.Adj (label i) (label j)
  noCross : ∀ u v : Fin 5,¬G.Adj (label (p u)) (label (q v))

theorem view {V : Type} {G : SimpleGraph V} (R : Rim G) (H : SimpleGraph (Fin 12))
    (minimum : ∀ i,6≤(G.comap R.vertex).degree i) (incl : G.comap R.vertex≤H)
    (closed : ∀ i j,i≠j → ¬H.Adj i j → H.degree i+H.degree j≤12)
    (D : Split H) : Nonempty (View G R) := by
  classical
  let J := G.comap R.vertex
  let f (i : Fin 12) := D.anchor+i
  have injective : Function.Injective f := fun _ _ same=>add_left_cancel same
  let label : Fin 12 ↪ V := ⟨R.vertex ∘ f,R.vertex.injective.comp injective⟩
  have covers : Set.range label=Set.range R.vertex := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,rfl⟩
    rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective injective i
    exact ⟨j,rfl⟩
  have low (i : Fin 12) (free : i≠0 ∧ i≠6) : f i∉upper H := by
    rw [D.anchors]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨fun same=>free.1 (add_left_cancel (a:=D.anchor) ?_),
      fun same=>free.2 (add_left_cancel (a:=D.anchor) same)⟩
    simpa [f] using same
  have high (i : Fin 12) (atAnchor : i=0 ∨ i=6) : f i∈upper H := by
    rw [D.anchors]
    rcases atAnchor with rfl|rfl <;> simp [f]
  have hMinimum (i : Fin 12) : 6≤H.degree i := (minimum i).trans (J.degree_le_of_le incl)
  have keep (u v : Fin 12) (ordinary : f u∉upper H) (edge : H.Adj (f u) (f v)) :
      G.Adj (label u) (label v) := by
    have same := C13BipartiteRim.lower_edges_retained J H incl minimum (f u)
      (lower_degree H hMinimum (f u) ordinary)
    have neigh := (H.mem_neighborFinset (f u) (f v)).mpr edge
    rw [←same] at neigh
    exact (J.mem_neighborFinset (f u) (f v)).mp neigh
  have first (u : Fin 5) : f (p u)∈block D.anchor :=
    Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  have second (u : Fin 5) : f (q u)∈block (D.anchor+6) := by
    refine Finset.mem_image.mpr ⟨u,Finset.mem_univ _,?_⟩
    simp only [f,q,p,add_assoc]
  refine ⟨⟨label,covers,?_,?_⟩⟩
  · intro i j edge
    rcases patterns i j edge with ⟨a,b⟩ | ⟨a,b⟩ | ⟨u,v,rfl,rfl,ne⟩ | ⟨u,v,rfl,rfl,ne⟩
    · have different : i≠j := fun same=>a.elim (fun zero=>b.1 (same ▸ zero)) (fun six=>b.2 (same ▸ six))
      exact (keep j i (low j b) ((upper_universal H hMinimum closed (f i) (high i a) (f j)
        (fun same=>different (injective same))).symm)).symm
    · have different : i≠j := fun same=>b.elim (fun zero=>a.1 (same.symm ▸ zero)) (fun six=>a.2 (same.symm ▸ six))
      exact keep i j (low i a) ((upper_universal H hMinimum closed (f j) (high j b) (f i)
        (fun same=>different (injective same.symm))).symm)
    · exact keep (p u) (p v) (low _ (p_unmarked u))
        (D.first_clique _ (first u) _ (first v) (fun same=>ne (injective same)))
    exact keep (q u) (q v) (low _ (q_unmarked u))
      (D.second_clique _ (second u) _ (second v) (fun same=>ne (injective same)))
  intro u v edge
  exact D.no_cross _ (first u) _ (second v) (incl edge)

theorem exclude {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rim G} (D : View G R)
    (large : 12<Fintype.card V) (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (noThree : NoThreeComponents G) : False := by
  classical
  have noTouch (i : Fin 12) (ordinary : i≠0 ∧ i≠6) {x : V} (outside : x∉Set.range D.label) :
      ¬G.Adj (D.label i) x := by
    intro edge
    obtain ⟨old,start⟩ : D.label i∈Set.range R.vertex := D.covers ▸ ⟨i,rfl⟩
    have off : x∉Set.range R.vertex := by rwa [←D.covers]
    have touch : G.Adj (R.vertex old) x := start.symm ▸ edge
    obtain ⟨other,different,E,path,length,clean⟩ := C13RimEars.from_attachment R deletion old off touch
    obtain ⟨j,last⟩ : R.vertex other∈Set.range D.label := D.covers.symm ▸ ⟨other,rfl⟩
    have ne : j≠i := fun same=>different (R.vertex.injective (start.trans ((congrArg D.label same).symm.trans last)))
    have admissible : !true || !C13RimTemplates.anchor j || !C13RimTemplates.anchor i := by
      simp [C13RimTemplates.anchor,ordinary.1,ordinary.2]
    obtain ⟨P,pPath,pLength,within⟩ := C13RimTemplates.transport D.label true D.real j i ne admissible
    apply C13RimEars.forbidden R ceiling (fun same=>different (R.vertex.injective same)) E
      (P.copy last start.symm) path clean (by simpa using pPath)
    · intro z member
      rw [←D.covers]
      exact within z (by simpa using member)
    rw [Walk.length_copy,pLength]
    change 13≤E.length+11
    omega
  obtain ⟨w,exterior⟩ : ∃ w : V,w∉Set.range D.label := by
    by_contra! full
    exact (not_le_of_gt large) (by simpa using Fintype.card_le_of_surjective D.label (fun z=>full z))
  let x := D.label 0
  let y := D.label 6
  have xy : x≠y := fun same=>(by decide : (0 : Fin 12)≠6) (D.label.injective same)
  let S := ↥(({x,y} : Set V)ᶜ)
  let colour (u : S) : Fin 3 :=
    if first : ∃ i : Fin 5,u.val=D.label (p i) then 0
    else if second : ∃ i : Fin 5,u.val=D.label (q i) then 1 else 2
  have classify (u : S) :
      (∃ i : Fin 5,u.val=D.label (p i)) ∨ (∃ i : Fin 5,u.val=D.label (q i)) ∨
      u.val∉Set.range D.label := by
    by_cases inside : u.val∈Set.range D.label
    · obtain ⟨i,eq⟩ := inside
      rcases positions i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
      · exact (u.property (Set.mem_insert_iff.mpr (Or.inl eq.symm))).elim
      · exact (u.property (Set.mem_insert_iff.mpr (Or.inr eq.symm))).elim
      · exact Or.inl ⟨j,eq.symm⟩
      exact Or.inr (Or.inl ⟨j,eq.symm⟩)
    exact Or.inr (Or.inr inside)
  have pColour (u : S) (i : Fin 5) (eq : u.val=D.label (p i)) : colour u=0 := by
    simp only [colour,dite_eq_left (show ∃ j,u.val=D.label (p j) from ⟨i,eq⟩)]
  have qColour (u : S) (i : Fin 5) (eq : u.val=D.label (q i)) : colour u=1 := by
    have apart : ¬∃ j,u.val=D.label (p j) := by
      rintro ⟨j,e⟩
      have side : p j≠q i := by simpa [p,q] using C13RimPositions.blocks_disjoint 0 j i
      exact side (D.label.injective (e.symm.trans eq))
    simp only [colour,dite_eq_right apart,dite_eq_left (show ∃ j,u.val=D.label (q j) from ⟨i,eq⟩)]
  have outsideColour (u : S) (outside : u.val∉Set.range D.label) : colour u=2 := by
    have pAbsent : ¬∃ i,u.val=D.label (p i) := fun ⟨i,hit⟩=>outside ⟨p i,hit.symm⟩
    have qAbsent : ¬∃ i,u.val=D.label (q i) := fun ⟨i,hit⟩=>outside ⟨q i,hit.symm⟩
    simp only [colour,dite_eq_right pAbsent,dite_eq_right qAbsent]
  have monochromatic (u v : S) (edge : (AfterCut G x y).Adj u v) : colour u=colour v := by
    change G.Adj u.val v.val at edge
    rcases classify u with ⟨i,atU⟩|⟨i,atU⟩|offU <;>
      rcases classify v with ⟨j,atV⟩|⟨j,atV⟩|offV
    · exact (pColour u i atU).trans (pColour v j atV).symm
    · exact (D.noCross i j (by rwa [atU,atV] at edge)).elim
    · exact (noTouch (p i) (p_unmarked i) offV (by rwa [atU] at edge)).elim
    · exact (D.noCross j i (by have rev:=edge.symm;rwa [atU,atV] at rev)).elim
    · exact (qColour u i atU).trans (qColour v j atV).symm
    · exact (noTouch (q i) (q_unmarked i) offV (by rwa [atU] at edge)).elim
    · exact (noTouch (p j) (p_unmarked j) offU (by have rev:=edge.symm;rwa [atV] at rev)).elim
    · exact (noTouch (q j) (q_unmarked j) offU (by have rev:=edge.symm;rwa [atV] at rev)).elim
    exact (outsideColour u offU).trans (outsideColour v offV).symm
  have across {u v : S} (same : (AfterCut G x y).connectedComponentMk u=(AfterCut G x y).connectedComponentMk v) :
      colour u=colour v := by
    obtain ⟨walk⟩ := SimpleGraph.ConnectedComponent.eq.mp same
    clear same
    induction walk with
    | nil => rfl
    | cons e tail ih => exact (monochromatic _ _ e).trans ih
  let a : S := ⟨D.label (p 0),fun h=>(Set.mem_insert_iff.mp h).elim
    (fun e=>(p_unmarked 0).1 (D.label.injective e)) (fun e=>(p_unmarked 0).2 (D.label.injective e))⟩
  let b : S := ⟨D.label (q 0),fun h=>(Set.mem_insert_iff.mp h).elim
    (fun e=>(q_unmarked 0).1 (D.label.injective e)) (fun e=>(q_unmarked 0).2 (D.label.injective e))⟩
  let c : S := ⟨w,fun h=>(Set.mem_insert_iff.mp h).elim (fun e=>exterior ⟨0,e.symm⟩)
    (fun e=>exterior ⟨6,e.symm⟩)⟩
  have ca := pColour a 0 rfl
  have cb := qColour b 0 rfl
  have cc := outsideColour c exterior
  exact noThree x y xy a b c (fun h=>by have k:=across h;rw [ca,cb] at k;omega)
    (fun h=>by have k:=across h;rw [ca,cc] at k;omega)
    (fun h=>by have k:=across h;rw [cb,cc] at k;omega)

#print axioms view
#print axioms exclude
end Erdos556External.C13SplitRim
