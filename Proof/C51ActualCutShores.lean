module
import all Erdos556External.SeparatorGeometry

/-! Locate one actual connected component in each named shore of a cut. -/
namespace Erdos556External.C51ActualCutShores

open SimpleGraph

universe u
set_option autoImplicit false

structure Shores {V : Type u} (G : SimpleGraph V) (D : Set V) (A R : List V) where
  left : (G.induce Dᶜ).ConnectedComponent
  right : (G.induce Dᶜ).ConnectedComponent
  different : right≠left
  leftOn : ∀ x : left,x.val.val∈A
  rightOn : ∀ x : right,x.val.val∈R

theorem locate {V : Type u} (G : SimpleGraph V) (D : Set V)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (allRemoved : ∀ x : V,x∈S ↔ x∈D) (nonemptyA : A≠[]) (nonemptyR : R≠[])
    (noCross : ∀ x∈A, ∀ y∈R, ¬G.Adj x y) : Nonempty (Shores G D A R) := by
  classical
  obtain ⟨onceAS,_,apart⟩ := List.nodup_append.mp once
  obtain ⟨_,_,apartAS⟩ := List.nodup_append.mp onceAS
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A nonemptyA
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil R nonemptyR
  let J := G.induce Dᶜ
  let a' : ↥(Dᶜ) := ⟨a,fun h => apartAS a ha a ((allRemoved a).2 h) rfl⟩
  let w' : ↥(Dᶜ) := ⟨w,fun h => apart w (List.mem_append_right A ((allRemoved w).2 h)) w hw rfl⟩
  let C := J.connectedComponentMk a'
  let B := J.connectedComponentMk w'
  have stableR {x y : ↥(Dᶜ)} (inR : x.val∈R) (edge : J.Adj x y) : y.val∈R := by
    rcases List.mem_append.mp (cover y.val) with inside | right
    · rcases List.mem_append.mp inside with left | removed
      · exact (noCross y.val left x.val inR (show G.Adj x.val y.val from edge).symm).elim
      · exact (y.property ((allRemoved y.val).1 removed)).elim
    · exact right
  have stableA {x y : ↥(Dᶜ)} (inA : x.val∈A) (edge : J.Adj x y) : y.val∈A := by
    rcases List.mem_append.mp (cover y.val) with inside | right
    · rcases List.mem_append.mp inside with left | removed
      · exact left
      · exact (y.property ((allRemoved y.val).1 removed)).elim
    · exact (noCross x.val inA y.val right edge).elim
  have reachableOn (L : List V) (z : ↥(Dᶜ)) (hz : z.val∈L)
      (stable : ∀ x y : ↥(Dᶜ),x.val∈L → J.Adj x y → y.val∈L)
      (x : ↥(Dᶜ)) (reaches : J.Reachable z x) : x.val∈L := by
    have traverse := (J.reachable_iff_reflTransGen z x).1 reaches
    clear reaches
    induction traverse with
    | refl => exact hz
    | tail _ edge ih => exact stable _ _ ih edge
  have onA (x : C) : x.val.val∈A :=
    reachableOn A a' ha (fun _ _ => stableA) x.val (ConnectedComponent.exact x.property.symm)
  have onR (x : B) : x.val.val∈R :=
    reachableOn R w' hw (fun _ _ => stableR) x.val (ConnectedComponent.exact x.property.symm)
  have separate : B≠C := by
    intro equal
    have placed : a'∈B.supp := by
      change C=B
      exact equal.symm
    exact apart a (List.mem_append_left S ha) a (onR ⟨a',placed⟩) rfl
  exact ⟨⟨C,B,separate,onA,onR⟩⟩

theorem rightOrder {V : Type u} [Finite V] {G : SimpleGraph V} {D : Set V}
    {A R : List V} (cut : Shores G D A R) (once : R.Nodup) : Nat.card cut.right≤R.length := by
  classical
  let put : cut.right → (R.toFinset : Set V) :=
    fun x => ⟨x.val.val,List.mem_toFinset.2 (cut.rightOn x)⟩
  have injective : Function.Injective put := by
    intro x y eq
    have equal : x.val.val=y.val.val := congrArg (fun z : ↥(R.toFinset : Set V) => z.val) eq
    exact Subtype.ext (Subtype.ext equal)
  have size := Nat.card_le_card_of_injective put injective
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup once] at size
  exact size

#print axioms locate
#print axioms rightOrder
end Erdos556External.C51ActualCutShores
