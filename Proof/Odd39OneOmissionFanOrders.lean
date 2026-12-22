module
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Christian Hissibini, private. Inspect the finite path orders used to insert one
vertex into the almost complete small detour, with its original endpoints and one permitted omitted edge. -/
namespace Erdos556External.Odd39OneOmissionFanOrders

set_option autoImplicit false
set_option maxRecDepth 16384

abbrev I := 6
def allowed (u v a b : Fin I)  : Option (Fin I) → Option (Fin I) → Prop
  | none, none => False
  | some x, none | none, some x => x=u ∨ x=v
  | some x, some y => x≠y ∧ ¬((x=a ∧ y=b) ∨ (x=b ∧ y=a))

private instance (u v a b : Fin I)  (x y : Option (Fin I)) :
    Decidable (allowed u v a b x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

private def pick (p : List (Option (Fin I))) (i : Nat) : Option (Fin I) := p[i]?.getD none

private def fits (u v a b : Fin I)  (p : List (Option (Fin I))) : Prop :=
  p.length=I+1 ∧ p.Nodup ∧ pick p 0=some 0 ∧ pick p I=some 5 ∧
    ∀ i : Fin I, allowed u v a b (pick p i.val) (pick p (i.val+1))

private instance (u v a b : Fin I)  (p : List (Option (Fin I))) :
    Decidable (fits u v a b p) := by unfold fits; infer_instance

private def table : Nat → List (List (Option (Fin I)))
  | 1 => [[some 0, none, some 1, some 2, some 3, some 4, some 5]]
  | 2 => [[some 0, none, some 2, some 1, some 3, some 4, some 5], [some 0, none, some 2, some 1, some 4, some 3, some 5]]
  | 3 => [[some 0, none, some 3, some 2, some 1, some 4, some 5], [some 0, none, some 3, some 1, some 2, some 4, some 5]]
  | 4 => [[some 0, none, some 4, some 3, some 2, some 1, some 5], [some 0, none, some 4, some 1, some 2, some 3, some 5]]
  | 8 => [[some 0, some 1, none, some 2, some 3, some 4, some 5]]
  | 9 => [[some 0, some 1, none, some 3, some 2, some 4, some 5], [some 0, some 2, some 1, none, some 3, some 4, some 5]]
  | 10 => [[some 0, some 1, none, some 4, some 3, some 2, some 5], [some 0, some 1, none, some 4, some 2, some 3, some 5]]
  | 11 => [[some 0, some 4, some 3, some 2, some 1, none, some 5], [some 0, some 2, some 3, some 4, some 1, none, some 5]]
  | 15 => [[some 0, some 1, some 2, none, some 3, some 4, some 5]]
  | 16 => [[some 0, some 1, some 2, none, some 4, some 3, some 5], [some 0, some 1, some 3, some 2, none, some 4, some 5]]
  | 17 => [[some 0, some 1, some 4, some 3, some 2, none, some 5], [some 0, some 1, some 3, some 4, some 2, none, some 5]]
  | 22 => [[some 0, some 1, some 2, some 3, none, some 4, some 5]]
  | 23 => [[some 0, some 1, some 2, some 4, some 3, none, some 5], [some 0, some 2, some 1, some 4, some 3, none, some 5]]
  | 29 => [[some 0, some 1, some 2, some 3, some 4, none, some 5]]
  | _ => []

set_option maxHeartbeats 14000000 in
private theorem checked (u : Fin I) :
    ∀ v a b : Fin I, u<v → (u≠0 ∨ v≠5) → a<b → a.val+1≠b.val → 
    (table (u.val*I+v.val)).any (fun p=>decide (fits u v a b p))=true := by
  have cases : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by
    have bound : u.val<6 := u.isLt
    have values : u.val=0 ∨ u.val=1 ∨ u.val=2 ∨ u.val=3 ∨ u.val=4 ∨ u.val=5 := by omega
    rcases values with hit|hit|hit|hit|hit|hit
    · exact Or.inl (Fin.ext hit)
    · exact Or.inr (Or.inl (Fin.ext hit))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hit)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hit))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hit)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext hit)))))
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem choose (u v a b : Fin I)  (order : u<v) (inside : u≠0 ∨ v≠5)
    (orderedMissing : a<b) (nonconsecutive : a.val+1≠b.val) :
    ∃ f : Fin (I+1)→Option (Fin I), Function.Injective f ∧ f 0=some 0 ∧ f 6=some 5 ∧
      ∀ i : Fin I, allowed u v a b (f i.castSucc) (f i.succ) := by
  obtain ⟨p,_,entry⟩ := List.any_eq_true.mp (checked u v a b order inside orderedMissing nonconsecutive)
  obtain ⟨sz,unique,first,last,each⟩ := (of_decide_eq_true entry : fits u v a b p)
  let f (i : Fin (I+1)) := pick p i.val
  have injective : Function.Injective f := by
    intro i j equation
    apply Fin.ext
    have iRoom : i.val<p.length := by omega
    have jRoom : j.val<p.length := by omega
    have agree : p[i.val]=p[j.val] := by
      simpa only [f,pick,getElem?_pos p i.val iRoom,getElem?_pos p j.val jRoom,Option.getD_some] using equation
    exact unique.eq_of_getElem_eq iRoom jRoom agree
  exact ⟨f,injective,first,last,each⟩

#print axioms choose
end Erdos556External.Odd39OneOmissionFanOrders
