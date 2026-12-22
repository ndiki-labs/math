module
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Christian Hissibini, private. Two compatible orders for each pair
on a seven-vertex detour. A single omitted edge can obstruct at most
one of the orders that insert the exterior vertex. -/
namespace Erdos556External.Odd70NearCompleteOrder

set_option autoImplicit false
set_option maxRecDepth 8192

private abbrev Candidate := Fin 7 × Fin 7 × List (Option (Fin 7))

def allowed (u v a b : Fin 7) : Option (Fin 7) → Option (Fin 7) → Prop
  | none, none => False
  | some x, none | none, some x => x=u ∨ x=v
  | some x, some y => ¬(x=a ∧ y=b ∨ x=b ∧ y=a)

private instance (u v a b : Fin 7) (x y : Option (Fin 7)) : Decidable (allowed u v a b x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

private def atIndex (p : List (Option (Fin 7))) (i : Nat) : Option (Fin 7) := p[i]?.getD none

private def fits (u v a b : Fin 7) (c : Candidate) : Prop :=
  c.1=u ∧ c.2.1=v ∧ c.2.2.length=8 ∧ c.2.2.Nodup ∧
  atIndex c.2.2 0=some 0 ∧ atIndex c.2.2 7=some 6 ∧
    ∀ i : Fin 7,allowed u v a b (atIndex c.2.2 i.val) (atIndex c.2.2 (i.val+1))

private instance (u v a b : Fin 7) (c : Candidate) : Decidable (fits u v a b c) := by
  unfold fits
  infer_instance

private def table : List Candidate := [
  (0, 1, [some 0, none, some 1, some 2, some 3, some 4, some 5, some 6]),
  (0, 1, [some 0, none, some 1, some 3, some 5, some 2, some 4, some 6]),
  (0, 2, [some 0, none, some 2, some 1, some 3, some 4, some 5, some 6]),
  (0, 2, [some 0, none, some 2, some 3, some 5, some 1, some 4, some 6]),
  (0, 3, [some 0, none, some 3, some 1, some 2, some 4, some 5, some 6]),
  (0, 3, [some 0, none, some 3, some 2, some 5, some 1, some 4, some 6]),
  (0, 4, [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]),
  (0, 4, [some 0, none, some 4, some 2, some 5, some 1, some 3, some 6]),
  (0, 5, [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]),
  (0, 5, [some 0, none, some 5, some 2, some 4, some 1, some 3, some 6]),
  (1, 2, [some 0, some 1, none, some 2, some 3, some 4, some 5, some 6]),
  (1, 2, [some 0, some 3, some 5, some 1, none, some 2, some 4, some 6]),
  (1, 3, [some 0, some 1, none, some 3, some 2, some 4, some 5, some 6]),
  (1, 3, [some 0, some 2, some 5, some 1, none, some 3, some 4, some 6]),
  (1, 4, [some 0, some 1, none, some 4, some 2, some 3, some 5, some 6]),
  (1, 4, [some 0, some 2, some 5, some 1, none, some 4, some 3, some 6]),
  (1, 5, [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6]),
  (1, 5, [some 0, some 2, some 4, some 1, none, some 5, some 3, some 6]),
  (1, 6, [some 0, some 2, some 3, some 4, some 5, some 1, none, some 6]),
  (1, 6, [some 0, some 3, some 5, some 2, some 4, some 1, none, some 6]),
  (2, 3, [some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]),
  (2, 3, [some 0, some 2, none, some 3, some 5, some 1, some 4, some 6]),
  (2, 4, [some 0, some 1, some 2, none, some 4, some 3, some 5, some 6]),
  (2, 4, [some 0, some 2, none, some 4, some 5, some 1, some 3, some 6]),
  (2, 5, [some 0, some 1, some 2, none, some 5, some 3, some 4, some 6]),
  (2, 5, [some 0, some 2, none, some 5, some 4, some 1, some 3, some 6]),
  (2, 6, [some 0, some 1, some 3, some 4, some 5, some 2, none, some 6]),
  (2, 6, [some 0, some 3, some 5, some 1, some 4, some 2, none, some 6]),
  (3, 4, [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6]),
  (3, 4, [some 0, some 2, some 4, none, some 3, some 5, some 1, some 6]),
  (3, 5, [some 0, some 1, some 2, some 3, none, some 5, some 4, some 6]),
  (3, 5, [some 0, some 2, some 4, some 1, some 3, none, some 5, some 6]),
  (3, 6, [some 0, some 1, some 2, some 4, some 5, some 3, none, some 6]),
  (3, 6, [some 0, some 2, some 5, some 1, some 4, some 3, none, some 6]),
  (4, 5, [some 0, some 1, some 2, some 3, some 4, none, some 5, some 6]),
  (4, 5, [some 0, some 2, some 4, none, some 5, some 1, some 3, some 6]),
  (4, 6, [some 0, some 1, some 2, some 3, some 5, some 4, none, some 6]),
  (4, 6, [some 0, some 2, some 5, some 1, some 3, some 4, none, some 6]),
  (5, 6, [some 0, some 1, some 2, some 3, some 4, some 5, none, some 6]),
  (5, 6, [some 0, some 2, some 4, some 1, some 3, some 5, none, some 6])]
set_option maxHeartbeats 4000000 in
private theorem covered : ∀ u v a b : Fin 7,u<v → (u≠0 ∨ v≠6) →
    table.any (fun c=>decide (fits u v a b c))=true := by decide +kernel

theorem choose (u v a b : Fin 7) (order : u<v) (inside : u≠0 ∨ v≠6) :
    ∃ f : Fin 8→Option (Fin 7),Function.Injective f ∧ f 0=some 0 ∧ f 7=some 6 ∧
      ∀ i : Fin 7,allowed u v a b (f i.castSucc) (f i.succ) := by
  obtain ⟨c,_,test⟩ := List.any_eq_true.mp (covered u v a b order inside)
  have ok : fits u v a b c := of_decide_eq_true test
  obtain ⟨_,_,sz,unique,first,last,each⟩ := ok
  let f (i : Fin 8) := atIndex c.2.2 i.val
  have injective : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have iRoom : i.val<c.2.2.length := by omega
    have jRoom : j.val<c.2.2.length := by omega
    have agree : c.2.2[i.val]=c.2.2[j.val] := by
      simpa only [f,atIndex,getElem?_pos c.2.2 i.val iRoom,
        getElem?_pos c.2.2 j.val jRoom,Option.getD_some] using e
    exact unique.eq_of_getElem_eq iRoom jRoom agree
  exact ⟨f,injective,first,last,each⟩

#print axioms choose
end Erdos556External.Odd70NearCompleteOrder
