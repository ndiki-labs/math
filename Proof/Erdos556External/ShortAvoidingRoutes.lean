module
import all Erdos556External.ShortAlphaTwoPaths

/-! Private #556, Christian Hissibini. Actual short paths after deletion
of at most two witnesses, and their at most two internal vertices. These
are the routes used by the bounded robust core; no route is postulated.
-/
namespace Erdos556External.ShortAvoidingRoutes

open SimpleGraph
open scoped Classical
universe u

structure Route {V : Type u} (G : SimpleGraph V) (a b : V) (banned : Finset V) where
  walk : G.Walk a b
  path : walk.IsPath
  short : walk.length ≤ 3
  clean : ∀ x ∈ walk.support, x ∉ banned

noncomputable def interior {V : Type u} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : Finset V := p.support.toFinset \ {a,b}

theorem mem_interior {V : Type u} {G : SimpleGraph V} {a b x : V}
    (p : G.Walk a b) : x ∈ interior p ↔ x ∈ p.support ∧ x ≠ a ∧ x ≠ b := by
  classical
  simp [interior,not_or]

theorem interior_le_two {V : Type u} {G : SimpleGraph V} {a b : V} {banned : Finset V}
    (r : Route G a b banned) (different : a ≠ b) : (interior r.walk).card ≤ 2 := by
  classical
  have endpoints : ({a,b} : Finset V) ⊆ r.walk.support.toFinset := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr r.walk.start_mem_support
    · exact List.mem_toFinset.mpr r.walk.end_mem_support
  have count := Finset.card_sdiff_add_card_eq_card endpoints
  rw [Finset.card_pair different,List.toFinset_card_of_nodup r.path.support_nodup,
    r.walk.length_support] at count
  change (interior r.walk).card+2=r.walk.length+1 at count
  have short := r.short
  omega

theorem exists_route {V : Type u} [Finite V] (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2)
    (deletion : ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected)
    (banned : Finset V) (few : banned.card ≤ 2) (a b : V)
    (aFree : a ∉ banned) (bFree : b ∉ banned) : Nonempty (Route G a b banned) := by
  classical
  let U : Set V := (banned : Set V)ᶜ
  let H := G.induce U
  have connected : H.Connected := deletion banned (by simpa using (show banned.card < 3 by omega))
  have independent := ShortAlphaTwoPaths.independence_induce G independenceTwo U
  obtain ⟨p,path,short⟩ := ShortAlphaTwoPaths.exists_short_path H independent connected ⟨a,aFree⟩ ⟨b,bFree⟩
  let mapped := p.map (Embedding.induce U).toHom
  refine ⟨⟨mapped,?_,?_,?_⟩⟩
  · exact path.map Subtype.val_injective
  · change (p.map (Embedding.induce U).toHom).length ≤ 3
    rw [Walk.length_map]
    exact short
  · intro x hx
    have membership : x ∈ p.support.map Subtype.val := by
      change x ∈ (p.map (Embedding.induce U).toHom).support at hx
      rw [Walk.support_map] at hx
      exact hx
    obtain ⟨x',_,rfl⟩ := List.mem_map.mp membership
    exact x'.property

noncomputable def route {V : Type u} [Finite V] (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2)
    (deletion : ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected)
    (banned : Finset V) (few : banned.card ≤ 2) (a b : V)
    (aFree : a ∉ banned) (bFree : b ∉ banned) : Route G a b banned :=
  Classical.choice (exists_route G independenceTwo deletion banned few a b aFree bFree)

#check exists_route
#print axioms exists_route
#check interior_le_two
#print axioms interior_le_two

end Erdos556External.ShortAvoidingRoutes
