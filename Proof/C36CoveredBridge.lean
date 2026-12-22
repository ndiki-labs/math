module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C36CoveredBridge
open SimpleGraph
set_option autoImplicit false
universe u

/-- A connected graph whose unassigned vertices all touch an assigned side has a
bridge between sides with at most two unassigned internal vertices. -/
theorem exists_bridge {V : Type u} (G : SimpleGraph V) (left right : V→Prop)
    (separate : ∀ z,left z→¬right z)
    (leftVertex : ∃ z,left z) (rightVertex : ∃ z,right z)
    (touches : ∀ z,¬left z→¬right z→∃ v,G.Adj z v ∧ (left v∨right v))
    (noCross : ∀ u v,left u → right v → ¬G.Adj u v) (connected : G.Connected) :
    (∃ a z b,left a ∧ (¬left z ∧ ¬right z) ∧ right b ∧ G.Adj a z ∧ G.Adj z b) ∨
    (∃ a z w b,left a ∧ (¬left z ∧ ¬right z) ∧ (¬left w ∧ ¬right w) ∧ right b ∧
      G.Adj a z ∧ G.Adj z w ∧ G.Adj w b) := by
  classical
  by_contra missing
  let L (v : V) := left v ∨ ((¬left v ∧ ¬right v) ∧ ∃ a,left a ∧ G.Adj v a)
  let R (v : V) := right v ∨ ((¬left v ∧ ¬right v) ∧ ∃ b,right b ∧ G.Adj v b)
  have cover (v : V) : L v ∨ R v := by
    by_cases goodL : left v
    · exact Or.inl (Or.inl goodL)
    by_cases goodR : right v
    · exact Or.inr (Or.inl goodR)
    obtain ⟨w,edge,good|good⟩ := touches v goodL goodR
    · exact Or.inl (Or.inr ⟨⟨goodL,goodR⟩,w,good,edge⟩)
    exact Or.inr (Or.inr ⟨⟨goodL,goodR⟩,w,good,edge⟩)
  have noEdge {v w : V} (edge : G.Adj v w) (lv : L v) (rw : R w) : False := by
    rcases lv with first|⟨missV,a,first,va⟩
    · rcases rw with last|⟨missW,b,last,wb⟩
      · exact noCross v w first last edge
      exact missing (Or.inl ⟨v,w,b,first,missW,last,edge,wb⟩)
    rcases rw with last|⟨missW,b,last,wb⟩
    · exact missing (Or.inl ⟨a,v,w,first,missV,last,va.symm,edge⟩)
    exact missing (Or.inr ⟨a,v,w,b,first,missV,missW,last,va.symm,edge,wb⟩)
  obtain ⟨a,first⟩ := leftVertex
  obtain ⟨b,last⟩ := rightVertex
  obtain ⟨walk⟩ := connected.preconnected a b
  have stays {u v : V} (path : G.Walk u v) : L u→L v := by
    induction path with
    | nil => exact id
    | @cons a b c edge path ih =>
      intro onLeft
      rcases cover b with onLeftB|onRightB
      · exact ih onLeftB
      exact (noEdge edge onLeft onRightB).elim
  rcases stays walk (Or.inl first) with leftB|⟨missB,_⟩
  · exact separate b leftB last
  exact missB.2 last

#print axioms exists_bridge
end Erdos556External.C36CoveredBridge
