module
import all C13BrandtBalancedRemainder
import all C13ActualGirth
import all C12OutsidePacking
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. Close the bipartite-deletion case
of Brandt's induction using an actual balanced remainder. -/
namespace Erdos556External.C13BrandtBipartiteDeletion

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation)
open C13BipartiteDefects (side size_sum member)
open C13PathsOnDisjointSets (On connect closes)
open C12SpokeNormalization (idx shifted)

set_option autoImplicit false
set_option maxRecDepth 16384

private theorem bipartite_cycle_count {n k : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (R : Rim G k) (c : Bool) :
    k=2*(side (part ∘ R.vertices) c).card ∧ k≤2*(side part c).card := by
  classical
  let shade := part ∘ R.vertices
  have no_next (t : Bool) (i : Fin k) (hit : i∈side shade t) :
      Erdos556.next i∉side shade t := by
    intro other
    have li := (member shade t i).mp hit
    have ri := (member shade t (Erdos556.next i)).mp other
    have neq := proper _ _ (R.follows i (Erdos556.next i) rfl)
    exact neq (li.trans ri.symm)
  have x := C12OutsidePacking.single (side shade c) (no_next c)
  have y := C12OutsidePacking.single (side shade (!c)) (no_next (!c))
  have exact := size_sum shade c
  have same : k=2*(side shade c).card := by omega
  have sub : (side shade c).map R.vertices⊆side part c := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    exact (member part c _).mpr ((member shade c i).mp hi)
  obtain le := Finset.card_le_card sub
  rw [Finset.card_map] at le
  exact ⟨same,by omega⟩

private theorem pull_rim {n s k : Nat} (G : Graph s) (E : Fin n ↪ Fin s) (R : Rim G k)
    (inside : ∀ i,R.vertices i∈Set.range E) :
    Nonempty (Rim (G.induced E E.injective) k) := by
  classical
  let v (i : Fin k) := Classical.choose (inside i)
  have agrees (i : Fin k) : E (v i)=R.vertices i := Classical.choose_spec (inside i)
  refine ⟨⟨⟨v,?_⟩,?_⟩⟩
  · intro i j same
    exact R.vertices.injective ((agrees i).symm.trans ((congrArg E same).trans (agrees j)))
  intro i j move
  change G.adj (E (v i)) (E (v j))=true
  rw [agrees i,agrees j]
  exact R.follows i j move

private theorem anchors {n s : Nat} (G : Graph s) (E : Fin n ↪ Fin s) (u : Fin s)
    (image : ∀ x,x∈Set.range E↔x≠u)
    (odd : ¬(relation G).Bipartite)
    (dense : (s-1)*(s-1)/4+1<G.edgeCount)
    (part : Fin n→Bool)
    (proper : ∀ x y,(relation (G.induced E E.injective)).Adj x y→part x≠part y) :
    ∃ x y : Fin n,(relation (G.induced E E.injective)).Adj x y ∧
      (relation G).Adj (E x) u ∧ (relation G).Adj (E y) u := by
  obtain ⟨f,once,edges⟩ := C13ActualGirth.triangle_above_nonbipartite_ceiling G odd dense
  let R : Rim G 3 := ⟨⟨f,once⟩,edges⟩
  have hit : u∈Set.range R.vertices := by
    by_contra no
    obtain ⟨P⟩ := pull_rim G E R (fun i=>(image _).mpr (fun equal=>no ⟨i,equal⟩))
    have h := (bipartite_cycle_count (G.induced E E.injective) part proper P false).1
    omega
  obtain ⟨anchor,equal⟩ := hit
  let R' := shifted R anchor
  have start : R'.vertices 0=u := by
    have zero : ∀ i : Fin 3,idx i 0=i := by decide +kernel
    change R.vertices (idx anchor 0)=u
    simpa only [zero] using equal
  have fetch {i : Fin 3} (neq : i≠0) : R'.vertices i∈Set.range E :=
    (image _).mpr (fun h=>neq (R'.vertices.injective (h.trans start.symm)))
  obtain ⟨x,hx⟩ := fetch (show (1:Fin 3)≠0 by decide)
  obtain ⟨y,hy⟩ := fetch (show (2:Fin 3)≠0 by decide)
  refine ⟨x,y,?_,?_,?_⟩
  · change G.adj (E x) (E y)=true
    rw [hx,hy]
    exact R'.follows 1 2 (by decide)
  · rw [hx,←start]
    exact (relation G).symmetric (R'.follows 0 1 (by decide))
  rw [hy,←start]
  exact R'.follows 2 0 (by decide)

theorem longer {n s k : Nat} (G : Graph s) (E : Fin n ↪ Fin s) (u : Fin s)
    (image : ∀ x,x∈Set.range E↔x≠u)
    (odd : ¬(relation G).Bipartite)
    (dense : (s-1)*(s-1)/4+1<G.edgeCount)
    (part : Fin n→Bool)
    (proper : ∀ x y,(relation (G.induced E E.injective)).Adj x y→part x≠part y)
    (remainderDense : (n-1)*(n-1)+4<4*(G.induced E E.injective).edgeCount)
    (R : Rim G k) (off : ∀ i,R.vertices i≠u) :
    ∃ length,k<length ∧ G.ContainsCycle length := by
  obtain ⟨x,y,xy,xu,yu⟩ := anchors G E u image odd dense part proper
  let H := G.induced E E.injective
  obtain ⟨P⟩ := pull_rim G E R (fun i=>(image _).mpr (off i))
  have finish (x y : Fin n) (c : Bool) (hx : part x=c) (hy : part y= !c)
      (ordered : (side part (!c)).card≤(side part c).card)
      (one : (relation G).Adj (E x) u) (two : (relation G).Adj (E y) u) :
      ∃ length,k<length ∧ G.ContainsCycle length := by
    let b := (side part (!c)).card
    have bPos : 1≤b := Finset.card_pos.mpr ⟨y,(member part (!c) y).mpr hy⟩
    have upper : k≤2*b := (bipartite_cycle_count H part proper P (!c)).2
    obtain ⟨walk⟩ := C13BrandtBalancedRemainder.prescribed H part c proper hx hy ordered remainderDense
    let W : On (relation G) (2*b-1) (E x) (E y) (Set.range E) :=
      ⟨RamseyC9.Graph.SimplePath.liftInduced E E.injective walk,fun i=>⟨walk.vertex i,rfl⟩⟩
    let U : On (relation G) 0 u u {u} :=
      ⟨⟨fun _=>u,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
       fun _=>rfl⟩
    have separate : Disjoint (Set.range E) ({u} : Set (Fin s)) := by
      apply Set.disjoint_left.mpr
      intro z ze equal
      exact (image z).mp ze equal
    have cycle := closes G (connect W U separate two) ((relation G).symmetric one)
    exact ⟨_,by omega,cycle⟩
  have diff : part x≠part y := proper x y xy
  have choice : part y= !(part x) := (by decide +kernel : ∀ a b : Bool,a≠b→b= !a) _ _ diff
  by_cases order : (side part (!part x)).card≤(side part (part x)).card
  · exact finish x y (part x) rfl choice order xu yu
  have flip : (side part (!part y)).card≤(side part (part y)).card := by
    rw [choice,Bool.not_not]
    exact Nat.le_of_lt (Nat.lt_of_not_ge order)
  exact finish y x (part y) rfl (by rw [choice,Bool.not_not]) flip yu xu

#print axioms longer
end Erdos556External.C13BrandtBipartiteDeletion
