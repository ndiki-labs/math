module
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Christian Hissibini, private. Inspect the finite path orders used to insert one
vertex into the almost complete small detour, with its original endpoints. -/
namespace Erdos556External.Odd42TwoDefectOrders

set_option autoImplicit false
set_option maxRecDepth 16384

abbrev I := 7
def allowed (u v : Fin I) (a b c d : Fin I) : Option (Fin I) → Option (Fin I) → Prop
  | none, none => False
  | some x, none | none, some x => x=u ∨ x=v
  | some x, some y => ¬(x=a ∧ y=b ∨ x=b ∧ y=a) ∧ ¬(x=c ∧ y=d ∨ x=d ∧ y=c)

private instance (u v : Fin I) (a b c d : Fin I) (x y : Option (Fin I)) :
    Decidable (allowed u v a b c d x y) := by
  cases x <;> cases y <;> unfold allowed <;> infer_instance

private def pick (p : List (Option (Fin I))) (i : Nat) : Option (Fin I) := p[i]?.getD none

private def fits (u v : Fin I) (a b c d : Fin I) (p : List (Option (Fin I))) : Prop :=
  p.length=I+1 ∧ p.Nodup ∧ pick p 0=some 0 ∧ pick p I=some 6 ∧
    ∀ i : Fin I, allowed u v a b c d (pick p i.val) (pick p (i.val+1))

private instance (u v : Fin I) (a b c d : Fin I) (p : List (Option (Fin I))) :
    Decidable (fits u v a b c d p) := by unfold fits; infer_instance

private def table : Nat → List (List (Option (Fin I)))
  | 1 => [[some 0, none, some 1, some 2, some 3, some 4, some 5, some 6], [some 0, none, some 1, some 3, some 5, some 2, some 4, some 6], [some 0, none, some 1, some 4, some 3, some 5, some 2, some 6], [some 0, none, some 1, some 5, some 4, some 2, some 3, some 6], [some 0, none, some 1, some 2, some 4, some 3, some 5, some 6], [some 0, none, some 1, some 3, some 4, some 2, some 5, some 6], [some 0, none, some 1, some 2, some 3, some 5, some 4, some 6]]
  | 2 => [[some 0, none, some 2, some 1, some 3, some 4, some 5, some 6], [some 0, none, some 2, some 3, some 5, some 1, some 4, some 6], [some 0, none, some 2, some 4, some 3, some 5, some 1, some 6], [some 0, none, some 2, some 5, some 4, some 1, some 3, some 6], [some 0, none, some 2, some 1, some 4, some 3, some 5, some 6], [some 0, none, some 2, some 3, some 4, some 1, some 5, some 6], [some 0, none, some 2, some 1, some 3, some 5, some 4, some 6]]
  | 3 => [[some 0, none, some 3, some 1, some 2, some 4, some 5, some 6], [some 0, none, some 3, some 2, some 5, some 1, some 4, some 6], [some 0, none, some 3, some 4, some 2, some 5, some 1, some 6], [some 0, none, some 3, some 5, some 4, some 1, some 2, some 6], [some 0, none, some 3, some 1, some 4, some 2, some 5, some 6], [some 0, none, some 3, some 2, some 4, some 1, some 5, some 6], [some 0, none, some 3, some 1, some 2, some 5, some 4, some 6]]
  | 4 => [[some 0, none, some 4, some 1, some 2, some 3, some 5, some 6], [some 0, none, some 4, some 2, some 5, some 1, some 3, some 6], [some 0, none, some 4, some 3, some 2, some 5, some 1, some 6], [some 0, none, some 4, some 5, some 3, some 1, some 2, some 6], [some 0, none, some 4, some 1, some 3, some 2, some 5, some 6], [some 0, none, some 4, some 2, some 3, some 1, some 5, some 6], [some 0, none, some 4, some 1, some 2, some 5, some 3, some 6]]
  | 5 => [[some 0, none, some 5, some 1, some 2, some 3, some 4, some 6], [some 0, none, some 5, some 2, some 4, some 1, some 3, some 6], [some 0, none, some 5, some 3, some 2, some 4, some 1, some 6], [some 0, none, some 5, some 4, some 3, some 1, some 2, some 6], [some 0, none, some 5, some 1, some 3, some 2, some 4, some 6], [some 0, none, some 5, some 2, some 3, some 1, some 4, some 6], [some 0, none, some 5, some 1, some 2, some 4, some 3, some 6]]
  | 9 => [[some 0, some 1, none, some 2, some 3, some 4, some 5, some 6], [some 0, some 3, some 5, some 1, none, some 2, some 4, some 6], [some 0, some 4, some 1, none, some 2, some 5, some 3, some 6], [some 0, some 3, some 1, none, some 2, some 5, some 4, some 6], [some 0, some 3, some 4, some 1, none, some 2, some 5, some 6]]
  | 10 => [[some 0, some 1, none, some 3, some 2, some 4, some 5, some 6], [some 0, some 2, some 5, some 1, none, some 3, some 4, some 6], [some 0, some 4, some 1, none, some 3, some 5, some 2, some 6], [some 0, some 2, some 1, none, some 3, some 5, some 4, some 6], [some 0, some 2, some 4, some 1, none, some 3, some 5, some 6]]
  | 11 => [[some 0, some 1, none, some 4, some 2, some 3, some 5, some 6], [some 0, some 2, some 5, some 1, none, some 4, some 3, some 6], [some 0, some 3, some 1, none, some 4, some 5, some 2, some 6], [some 0, some 2, some 1, none, some 4, some 5, some 3, some 6], [some 0, some 2, some 3, some 1, none, some 4, some 5, some 6]]
  | 12 => [[some 0, some 1, none, some 5, some 2, some 3, some 4, some 6], [some 0, some 2, some 4, some 1, none, some 5, some 3, some 6], [some 0, some 3, some 1, none, some 5, some 4, some 2, some 6], [some 0, some 2, some 1, none, some 5, some 4, some 3, some 6], [some 0, some 2, some 3, some 1, none, some 5, some 4, some 6]]
  | 13 => [[some 0, some 2, some 3, some 4, some 5, some 1, none, some 6], [some 0, some 3, some 5, some 2, some 4, some 1, none, some 6], [some 0, some 4, some 3, some 5, some 2, some 1, none, some 6], [some 0, some 5, some 4, some 2, some 3, some 1, none, some 6], [some 0, some 2, some 4, some 3, some 5, some 1, none, some 6], [some 0, some 3, some 4, some 2, some 5, some 1, none, some 6], [some 0, some 2, some 3, some 5, some 4, some 1, none, some 6]]
  | 17 => [[some 0, some 1, some 2, none, some 3, some 4, some 5, some 6], [some 0, some 2, none, some 3, some 5, some 1, some 4, some 6], [some 0, some 4, some 5, some 2, none, some 3, some 1, some 6], [some 0, some 1, some 4, some 3, none, some 2, some 5, some 6], [some 0, some 1, some 5, some 2, none, some 3, some 4, some 6]]
  | 18 => [[some 0, some 1, some 2, none, some 4, some 3, some 5, some 6], [some 0, some 2, none, some 4, some 5, some 1, some 3, some 6], [some 0, some 3, some 5, some 2, none, some 4, some 1, some 6], [some 0, some 1, some 3, some 4, none, some 2, some 5, some 6], [some 0, some 1, some 5, some 2, none, some 4, some 3, some 6]]
  | 19 => [[some 0, some 1, some 2, none, some 5, some 3, some 4, some 6], [some 0, some 2, none, some 5, some 4, some 1, some 3, some 6], [some 0, some 3, some 4, some 2, none, some 5, some 1, some 6], [some 0, some 1, some 3, some 5, none, some 2, some 4, some 6], [some 0, some 1, some 4, some 2, none, some 5, some 3, some 6]]
  | 20 => [[some 0, some 1, some 3, some 4, some 5, some 2, none, some 6], [some 0, some 3, some 5, some 1, some 4, some 2, none, some 6], [some 0, some 4, some 3, some 5, some 1, some 2, none, some 6], [some 0, some 5, some 4, some 1, some 3, some 2, none, some 6], [some 0, some 1, some 4, some 3, some 5, some 2, none, some 6], [some 0, some 3, some 4, some 1, some 5, some 2, none, some 6], [some 0, some 1, some 3, some 5, some 4, some 2, none, some 6]]
  | 25 => [[some 0, some 1, some 2, some 3, none, some 4, some 5, some 6], [some 0, some 2, some 4, none, some 3, some 5, some 1, some 6], [some 0, some 3, none, some 4, some 1, some 5, some 2, some 6], [some 0, some 2, some 5, some 3, none, some 4, some 1, some 6]]
  | 26 => [[some 0, some 1, some 2, some 3, none, some 5, some 4, some 6], [some 0, some 2, some 4, some 1, some 3, none, some 5, some 6], [some 0, some 4, some 3, none, some 5, some 1, some 2, some 6], [some 0, some 1, some 4, some 3, none, some 5, some 2, some 6], [some 0, some 1, some 3, none, some 5, some 2, some 4, some 6]]
  | 27 => [[some 0, some 1, some 2, some 4, some 5, some 3, none, some 6], [some 0, some 2, some 5, some 1, some 4, some 3, none, some 6], [some 0, some 4, some 2, some 5, some 1, some 3, none, some 6], [some 0, some 5, some 4, some 1, some 2, some 3, none, some 6], [some 0, some 1, some 4, some 2, some 5, some 3, none, some 6], [some 0, some 2, some 4, some 1, some 5, some 3, none, some 6], [some 0, some 1, some 2, some 5, some 4, some 3, none, some 6]]
  | 33 => [[some 0, some 1, some 2, some 3, some 4, none, some 5, some 6], [some 0, some 2, some 4, none, some 5, some 1, some 3, some 6], [some 0, some 3, some 1, some 4, none, some 5, some 2, some 6], [some 0, some 2, some 1, some 4, none, some 5, some 3, some 6], [some 0, some 1, some 4, none, some 5, some 2, some 3, some 6]]
  | 34 => [[some 0, some 1, some 2, some 3, some 5, some 4, none, some 6], [some 0, some 2, some 5, some 1, some 3, some 4, none, some 6], [some 0, some 3, some 2, some 5, some 1, some 4, none, some 6], [some 0, some 5, some 3, some 1, some 2, some 4, none, some 6], [some 0, some 1, some 3, some 2, some 5, some 4, none, some 6], [some 0, some 2, some 3, some 1, some 5, some 4, none, some 6], [some 0, some 1, some 2, some 5, some 3, some 4, none, some 6]]
  | 41 => [[some 0, some 1, some 2, some 3, some 4, some 5, none, some 6], [some 0, some 2, some 4, some 1, some 3, some 5, none, some 6], [some 0, some 3, some 2, some 4, some 1, some 5, none, some 6], [some 0, some 4, some 3, some 1, some 2, some 5, none, some 6], [some 0, some 1, some 3, some 2, some 4, some 5, none, some 6], [some 0, some 2, some 3, some 1, some 4, some 5, none, some 6], [some 0, some 1, some 2, some 4, some 3, some 5, none, some 6]]
  | _ => []

set_option maxHeartbeats 14000000 in
private theorem checked (u : Fin I) :
    ∀ v a b c d : Fin I, u<v → (u≠0 ∨ v≠6) → a≤b → c≤d → 
    (table (u.val*I+v.val)).any (fun p=>decide (fits u v a b c d p))=true := by
  have cases : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 := by
    have bound : u.val<7 := u.isLt
    have values : u.val=0 ∨ u.val=1 ∨ u.val=2 ∨ u.val=3 ∨ u.val=4 ∨ u.val=5 ∨ u.val=6 := by omega
    rcases values with hit|hit|hit|hit|hit|hit|hit
    · exact Or.inl (Fin.ext hit)
    · exact Or.inr (Or.inl (Fin.ext hit))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext hit)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hit))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hit)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hit))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext hit))))))
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem choose (u v : Fin I) {a b c d : Fin I} (order : u<v) (inside : u≠0 ∨ v≠6) (ha : a≤b) (hc : c≤d) :
    ∃ f : Fin (I+1)→Option (Fin I), Function.Injective f ∧ f 0=some 0 ∧ f 7=some 6 ∧
      ∀ i : Fin I, allowed u v a b c d (f i.castSucc) (f i.succ) := by
  obtain ⟨p,_,entry⟩ := List.any_eq_true.mp (checked u v a b c d order inside ha hc)
  obtain ⟨sz,unique,first,last,each⟩ := (of_decide_eq_true entry : fits u v a b c d p)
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
end Erdos556External.Odd42TwoDefectOrders
