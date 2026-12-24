module
import all C13ColourBlockOutside
import all C13BipartiteDefects

/-! Christian Hissibini, private. A physical bipartite block of order
39 with stable cap twenty has shores 19+20. Every exterior vertex
meets the large shore only, and the exterior is a clique. -/
namespace Erdos556External.C13Bipartite39Exterior

open RamseyC9 C13BipartiteBlock
open C13BipartiteDefects (side size_sum independent)
set_option autoImplicit false
set_option maxHeartbeats 0

theorem shape (G : Graph 49) (label : Fin 39 ↪ Fin 49)
    (stable : StableCap G 20) (bip : (G.induced label).Bipartite)
    (one : ∀ (x : Fin 49),(∀ i,label i≠x) →
      ∀ i j,G.Adj x (label i) → G.Adj x (label j) → i=j) :
    ∃ part : Fin 39→Bool,∃ c : Bool,
      (C13BipartiteDefects.side part c).card=19 ∧ (C13BipartiteDefects.side part (!c)).card=20 ∧
      (∀ x y,(G.induced label).Adj x y→part x≠part y) ∧
      (∀ x,(∀ i,label i≠x) → ∃ j∈C13BipartiteDefects.side part (!c),G.Adj x (label j)) ∧
      (∀ x,(∀ i,label i≠x) → ∀ j∈C13BipartiteDefects.side part c,¬G.Adj x (label j)) ∧
      (∀ x y,(∀ i,label i≠x) → (∀ i,label i≠y) → x≠y → G.Adj x y) := by
  classical
  obtain ⟨part,proper⟩ := bip
  have stable_side (c : Bool) (x : Fin 49) (hx : x∈(C13BipartiteDefects.side part c).map label)
      (y : Fin 49) (hy : y∈(C13BipartiteDefects.side part c).map label) : ¬G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact independent (G.induced label) part proper c i hi j hj
  have sideCap (c : Bool) : (C13BipartiteDefects.side part c).card≤20 := by
    simpa using stable ((C13BipartiteDefects.side part c).map label) (stable_side c)
  obtain ⟨c,ordered⟩ : ∃ c : Bool,(C13BipartiteDefects.side part c).card≤(C13BipartiteDefects.side part (!c)).card := by
    by_cases sorted : (C13BipartiteDefects.side part false).card≤(C13BipartiteDefects.side part true).card
    · exact ⟨false,sorted⟩
    exact ⟨true,by simpa using Nat.le_of_lt (Nat.lt_of_not_ge sorted)⟩
  have sum := size_sum part c
  have left : (C13BipartiteDefects.side part c).card=19 := by have cap := sideCap (!c);omega
  have right : (C13BipartiteDefects.side part (!c)).card=20 := by omega
  let A := (C13BipartiteDefects.side part c).map label
  let B := (C13BipartiteDefects.side part (!c)).map label
  have fresh (x : Fin 49) (out : ∀ i,label i≠x) (b : Bool) : x∉(C13BipartiteDefects.side part b).map label := by
    intro mem
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp mem
    exact out i eq
  have attach (x : Fin 49) (out : ∀ i,label i≠x) :
      ∃ j∈C13BipartiteDefects.side part (!c),G.Adj x (label j) := by
    by_contra! none
    have bound := stable (insert x B) (by
      intro y hy z hz edge
      rcases Finset.mem_insert.mp hy with yh|oldY
      · subst y
        rcases Finset.mem_insert.mp hz with zh|oldZ
        · subst z
          exact G.loopless x edge
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp oldZ
        exact none j hj edge
      rcases Finset.mem_insert.mp hz with zh|oldZ
      · subst z
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp oldY
        exact none j hj (G.symmetric edge)
      exact stable_side (!c) y oldY z oldZ edge)
    have nx : x∉B := fresh x out (!c)
    rw [Finset.card_insert_of_notMem nx,Finset.card_map,right] at bound
    omega
  have clean (x : Fin 49) (out : ∀ i,label i≠x) (j : Fin 39) (hj : j∈C13BipartiteDefects.side part c) :
      ¬G.Adj x (label j) := by
    intro edge
    obtain ⟨i,hi,first⟩ := attach x out
    have eq := one x out i j first edge
    have p := (C13BipartiteDefects.member part (!c) i).mp hi
    have q := (C13BipartiteDefects.member part c j).mp hj
    rw [eq,q] at p
    cases c <;> simp at p
  refine ⟨part,c,left,right,proper,attach,clean,?_⟩
  intro x y xOut yOut ne
  by_contra noEdge
  have noBetween (z : Fin 49) (hz : z∈A) (w : Fin 49) (outside : ∀ i,label i≠w) :
      ¬G.Adj w z := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
    exact clean w outside j hj
  have upper := stable (insert x (insert y A)) (by
    intro u hu v hv edge
    simp only [Finset.mem_insert] at hu hv
    rcases hu with ux|uy|uA
    · subst u
      rcases hv with vx|vy|vA
      · subst v
        exact G.loopless x edge
      · subst v
        exact noEdge edge
      exact noBetween v vA x xOut edge
    · subst u
      rcases hv with vx|vy|vA
      · subst v
        exact noEdge (G.symmetric edge)
      · subst v
        exact G.loopless y edge
      exact noBetween v vA y yOut edge
    rcases hv with vx|vy|vA
    · subst v
      exact noBetween u uA x xOut (G.symmetric edge)
    · subst v
      exact noBetween u uA y yOut (G.symmetric edge)
    exact stable_side c u uA v vA edge)
  have noX : x∉insert y A := by simp [ne,fresh x xOut c,A]
  have noY : y∉A := fresh y yOut c
  rw [Finset.card_insert_of_notMem noX,Finset.card_insert_of_notMem noY,Finset.card_map,left] at upper
  omega

#print axioms shape
end Erdos556External.C13Bipartite39Exterior
