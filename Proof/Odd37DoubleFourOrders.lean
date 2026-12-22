module
import all Odd39FanPathLift
namespace Erdos556External.Odd37DoubleFourOrders

set_option autoImplicit false
set_option maxRecDepth 16384

def row (m : Fin 3) (i : Fin 4) : Fin 10 :=
  ([[1,3,7,8],[5,3,7,8],[1,3,5,7]] : List (List (Fin 10)))[m.val]?.getD [] |>
    fun l=>l[i.val]?.getD 0

def forward (m : Fin 3) (a b : Fin 4) (x y : Fin 10) : Prop :=
  (x.val+1=y.val ∧ y.val<7) ∨
  (m=2 ∧ x.val<7 ∧ y.val<7 ∧ x.val%2=1 ∧ y.val%2=0) ∨
  (x.val<7 ∧ x.val%2=0 ∧ (y=7 ∨ y=8)) ∨
  (y=9 ∧ (x=row m a ∨ x=row m b))

instance (m : Fin 3) (a b : Fin 4) (x y : Fin 10) : Decidable (forward m a b x y) := by
  unfold forward
  infer_instance

private def code : Nat → Nat → Nat → List (Fin 10)
  | 0, 0, 1 => [0,1,9,3,2,7,4,5,6]
  | 0, 0, 2 => [0,1,9,7,2,3,4,5,6]
  | 0, 0, 3 => [0,1,9,8,2,3,4,5,6]
  | 0, 1, 2 => [0,1,2,3,9,7,4,5,6]
  | 0, 1, 3 => [0,1,2,3,9,8,4,5,6]
  | 0, 2, 3 => [0,1,2,3,4,7,9,8,6]
  | 1, 0, 1 => [0,1,2,3,9,5,4,7,6]
  | 1, 0, 2 => [0,1,2,3,4,5,9,7,6]
  | 1, 0, 3 => [0,1,2,3,4,5,9,8,6]
  | 1, 1, 2 => [0,1,2,3,9,7,4,5,6]
  | 1, 1, 3 => [0,1,2,3,9,8,4,5,6]
  | 1, 2, 3 => [0,1,2,3,4,7,9,8,6]
  | 2, 0, 1 => [0,1,9,3,2,5,4,7,6]
  | 2, 0, 2 => [0,1,9,5,2,3,4,7,6]
  | 2, 0, 3 => [0,1,9,7,2,3,4,5,6]
  | 2, 1, 2 => [0,1,2,3,9,5,4,7,6]
  | 2, 1, 3 => [0,1,2,3,9,7,4,5,6]
  | 2, 2, 3 => [0,1,2,3,4,5,9,7,6]
  | _, _, _ => []

private def route (m : Fin 3) (a b : Fin 4) (i : Fin 9) : Fin 10 :=
  (code m.val a.val b.val)[i.val]?.getD 0

private def Ready (m : Fin 3) (a b : Fin 4) : Prop :=
  Function.Injective (route m a b) ∧ route m a b 0=0 ∧ route m a b 8=6 ∧
  ∀ i : Fin 8, forward m a b (route m a b i.castSucc) (route m a b i.succ) ∨
    forward m a b (route m a b i.succ) (route m a b i.castSucc)

instance (m : Fin 3) (a b : Fin 4) : Decidable (Ready m a b) := by
  unfold Ready Function.Injective
  infer_instance

private theorem fixed (m : Fin 3) : ∀ a b : Fin 4, a.val < b.val → Ready m a b := by
  fin_cases m <;> decide +kernel

theorem choose (m : Fin 3) (a b : Fin 4) (ordered : a.val < b.val) :
    ∃ f : Fin 9→Fin 10,Function.Injective f ∧ f 0=0 ∧ f 8=6 ∧
      ∀ i : Fin 8, forward m a b (f i.castSucc) (f i.succ) ∨ forward m a b (f i.succ) (f i.castSucc) :=
  ⟨route m a b,fixed m a b ordered⟩

#print axioms choose
end Erdos556External.Odd37DoubleFourOrders
