module
import all Odd37DoubleFourRoutes

namespace Erdos556External.Odd36SixLowSpecialOrders
set_option autoImplicit false

def third (late : Bool) : Fin 7 := if late then 6 else 4

def rows (i : Fin 4) : Fin 10 := if i=0 then 1 else if i=1 then 3 else if i=2 then 7 else 8

private def code (i j : Fin 4) : Fin 6 :=
  if i=0 then (if j=1 then 0 else if j=2 then 1 else 2)
  else if i=1 then (if j=2 then 3 else 4) else 5

def forward (u v : Bool) (i j : Fin 4) (x y : Fin 10) : Prop :=
  (x.val<7 ∧ y.val=x.val+1 ∧ y.val<7) ∨
  (x=1 ∧ (y=4 ∨ y=6)) ∨ (x=2 ∧ (y=0 ∨ y=4 ∨ y=5 ∨ y=6)) ∨
  ((x=0 ∨ x=2 ∨ x.val=(third u).val) ∧ y=7) ∨
  ((x=0 ∨ x=2 ∨ x.val=(third v).val) ∧ y=8) ∨
  (y=9 ∧ (x=rows i ∨ x=rows j))

private instance (u v : Bool) (i j : Fin 4) (x y : Fin 10) :
    Decidable (forward u v i j x y) := by unfold forward; infer_instance

private def order (a b : Bool) (pair : Fin 6) (i : Fin 8) : Fin 10 :=
  let table : List (List (Fin 10)) :=
    if !a && !b then [[0, 1, 9, 3, 2, 4, 5, 6],
   [0, 1, 9, 7, 2, 4, 5, 6],
   [0, 1, 9, 8, 2, 4, 5, 6],
   [0, 1, 4, 3, 9, 7, 2, 6],
   [0, 1, 4, 3, 9, 8, 2, 6],
   [0, 1, 4, 7, 9, 8, 2, 6]] else if !a then [[0, 1, 9, 3, 2, 4, 5, 6],
   [0, 1, 9, 7, 2, 4, 5, 6],
   [0, 1, 9, 8, 2, 4, 5, 6],
   [0, 1, 4, 3, 9, 7, 2, 6],
   [0, 1, 2, 4, 3, 9, 8, 6],
   [0, 1, 2, 4, 7, 9, 8, 6]] else if !b then [[0, 1, 9, 3, 2, 4, 5, 6],
   [0, 1, 9, 7, 2, 4, 5, 6],
   [0, 1, 9, 8, 2, 4, 5, 6],
   [0, 1, 2, 4, 3, 9, 7, 6],
   [0, 1, 4, 3, 9, 8, 2, 6],
   [0, 1, 2, 4, 8, 9, 7, 6]] else [[0, 1, 9, 3, 2, 4, 5, 6],
   [0, 1, 9, 7, 2, 4, 5, 6],
   [0, 1, 9, 8, 2, 4, 5, 6],
   [0, 1, 2, 4, 3, 9, 7, 6],
   [0, 1, 2, 4, 3, 9, 8, 6],
   [0, 1, 4, 2, 7, 9, 8, 6]]
  (table[pair.val]?.getD [])[i.val]?.getD 0

def direct (u : Bool) (i : Fin 8) : Fin 9 :=
  (if u then ([0,1,4,3,5,2,7,6] : List (Fin 9)) else [0,1,2,7,4,3,5,6])[i.val]?.getD 0

set_option maxRecDepth 32768 in
theorem route (u v : Bool) (i j : Fin 4) (ordered : i.val<j.val) :
    ∃ f : Fin 8→Fin 10,Function.Injective f ∧ f 0=0 ∧ f 7=6 ∧
      ∀ k : Fin 7,forward u v i j (f k.castSucc) (f k.succ) ∨ forward u v i j (f k.succ) (f k.castSucc) := by
  refine ⟨order u v (code i j),?_⟩
  have checked : ∀ (a b : Bool) (i j : Fin 4), i.val<j.val →
      Function.Injective (order a b (code i j)) ∧ order a b (code i j) 0=0 ∧ order a b (code i j) 7=6 ∧
      ∀ k : Fin 7,forward a b i j (order a b (code i j) k.castSucc) (order a b (code i j) k.succ) ∨
        forward a b i j (order a b (code i j) k.succ) (order a b (code i j) k.castSucc) := by decide +kernel
  exact checked u v i j ordered

#print axioms route
end Erdos556External.Odd36SixLowSpecialOrders
