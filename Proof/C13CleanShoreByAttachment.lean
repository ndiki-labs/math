module
import all C13PathBlockDecomposition
import all C13BipartiteBlock
import all C13BipartiteDefects

/-! Christian Hissibini, private. Remove the distinct attachment sites
from one bipartite shore. Representatives of distinct sites are
independent together with the other shore. -/
namespace Erdos556External.C13CleanShoreByAttachment

open RamseyC9 C13PathBlockDecomposition
open C13BipartiteDefects (side member independent size_sum)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false

private theorem representatives_nonadjacent {n : Nat} {G : Graph n} {B : VertexSubset n}
    (sealed : NoEar G B) (i j : Fin B.order) (different : i≠j)
    (x y : Fin n) (xFree : ∀ k,B.vertex k≠x) (yFree : ∀ k,B.vertex k≠y)
    (enter : G.Adj x (B.vertex i)) (leave : G.Adj y (B.vertex j)) : ¬G.Adj x y := by
  intro joined
  have separate : x≠y := fun eq=>G.loopless x (eq.symm ▸ joined)
  have endpoints : B.vertex i≠B.vertex j := fun eq=>different (B.injective eq)
  let chain : Erdos556.OddWindows.Path G.Adj 4 := Erdos556.IndexedPaths.ofList [B.vertex i,x,y,B.vertex j]
    ⟨by simp [xFree i,(xFree j).symm,yFree i,(yFree j).symm,separate,endpoints],
      .cons (G.symmetric enter) (.cons joined (.cons leave (.single _)))⟩ rfl
  let path : G.SimplePath 3 (B.vertex i) (B.vertex j) :=
    ⟨chain.vertex,chain.injective,rfl,rfl,chain.step⟩
  apply different (sealed path (by decide) ?_)
  intro k positive interior a
  have possibilities : k=⟨1,by decide⟩ ∨ k=⟨2,by decide⟩ := by
    have hi := k.isLt
    by_cases first : k.val=1
    · exact Or.inl (Fin.ext first)
    exact Or.inr (Fin.ext (by change k.val=2;omega))
  change B.vertex a≠chain.vertex k
  rcases possibilities with rfl|rfl
  · exact xFree a
  exact yFree a

noncomputable def clean {n : Nat} (G : Graph n) (B : VertexSubset n) (part : Fin B.order→Bool) (c : Bool) :
    Finset (Fin B.order) := by
  classical
  exact (side part c).filter (fun i=>∀ x,(∀ k,B.vertex k≠x) → ¬G.Adj x (B.vertex i))

theorem clean_minimum {n : Nat} {G : Graph n} (C : Blocks G) (B : VertexSubset n)
    (selected : B∈C.decomposition.blocks) (stable : StableCap G 20)
    (part : Fin B.order→Bool) (proper : ∀ x y,(G.induced B.vertex).Adj x y → part x≠part y)
    (c : Bool) : B.order-20≤(clean G B part c).card := by
  classical
  let dirty := (side part c).filter (fun i=>∃ x,(∀ k,B.vertex k≠x) ∧ G.Adj x (B.vertex i))
  have data (i : ↥dirty) : ∃ x,(∀ k,B.vertex k≠x) ∧ G.Adj x (B.vertex i.val) :=
    (Finset.mem_filter.mp i.property).2
  let witness (i : ↥dirty) := Classical.choose (data i)
  have bare (i : ↥dirty) : ∀ k,B.vertex k≠witness i := (Classical.choose_spec (data i)).1
  have touch (i : ↥dirty) : G.Adj (witness i) (B.vertex i.val) := (Classical.choose_spec (data i)).2
  have once : Function.Injective witness := by
    intro i j eq
    apply Subtype.ext
    exact C.decomposition.outside_attachment B selected (witness i) (bare i) i.val j.val
      (touch i) (eq.symm ▸ touch j)
  let map : ↥dirty ↪ Fin n := ⟨witness,once⟩
  let outer := dirty.attach.map map
  let label : Fin B.order ↪ Fin n := ⟨B.vertex,B.injective⟩
  let other := (side part (!c)).map label
  have outside (x : Fin n) (mem : x∈outer) : ∃ i : ↥dirty,witness i=x := by
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp mem
    exact ⟨i,eq⟩
  have apart : Disjoint outer other := Finset.disjoint_left.mpr (by
    intro x ox ix
    obtain ⟨i,rfl⟩ := outside x ox
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp ix
    exact bare i j eq)
  have stableOut (x : Fin n) (hx : x∈outer) (y : Fin n) (hy : y∈outer) : ¬G.Adj x y := by
    obtain ⟨i,rfl⟩ := outside x hx
    obtain ⟨j,rfl⟩ := outside y hy
    by_cases same : i=j
    · exact same ▸ G.loopless (witness i)
    have different : i.val≠j.val := fun eq=>same (Subtype.ext eq)
    exact representatives_nonadjacent (C.sealed B selected) i.val j.val different
      (witness i) (witness j) (bare i) (bare j) (touch i) (touch j)
  have stableOther (x : Fin n) (hx : x∈other) (y : Fin n) (hy : y∈other) : ¬G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact independent (G.induced B.vertex) part proper (!c) i hi j hj
  have stableCross (x : Fin n) (hx : x∈outer) (y : Fin n) (hy : y∈other) : ¬G.Adj x y := by
    obtain ⟨i,rfl⟩ := outside x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    intro edge
    have eq := C.decomposition.outside_attachment B selected (witness i) (bare i) i.val j (touch i) edge
    have first := (member part c i.val).mp (Finset.mem_filter.mp i.property).1
    have last := (member part (!c) j).mp hj
    rw [eq,last] at first
    cases c <;> simp at first
  have unionStable : ∀ x∈outer∪other,∀ y∈outer∪other,¬G.Adj x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with xa|xb <;> rcases Finset.mem_union.mp hy with ya|yb
    · exact stableOut x xa y ya
    · exact stableCross x xa y yb
    · exact fun e=>stableCross y ya x xb (G.symmetric e)
    exact stableOther x xb y yb
  have credit := stable (outer∪other) unionStable
  rw [Finset.card_union_of_disjoint apart] at credit
  change (dirty.attach.map map).card+((side part (!c)).map label).card≤20 at credit
  rw [Finset.card_map,Finset.card_attach,Finset.card_map] at credit
  have complementary : (clean G B part c).card+dirty.card=(side part c).card := by
    let good (i : Fin B.order) := ∀ x,(∀ k,B.vertex k≠x) → ¬G.Adj x (B.vertex i)
    have bad : dirty=(side part c).filter (fun i=>¬good i) := by
      ext i
      simp only [dirty,Finset.mem_filter,good,not_forall,not_not,exists_prop]
    change ((side part c).filter good).card+dirty.card=_
    rw [bad,Finset.card_filter_add_card_filter_not]
  have total := size_sum part c
  omega

#print axioms clean_minimum
end Erdos556External.C13CleanShoreByAttachment
