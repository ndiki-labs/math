module
import all Odd35LocalRoute

namespace Erdos556External.C32CompleteFiveRoute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
set_option autoImplicit false
universe u

private def edge (i j : Fin 5) : Option (Fin 6) → Option (Fin 6) → Prop
  | some a,some b => a≠b
  | none,some a | some a,none => a=i.castSucc ∨ a=j.castSucc
  | none,none => False

private instance (i j : Fin 5) (a b : Option (Fin 6)) : Decidable (edge i j a b) := by
  cases a <;> cases b <;> unfold edge <;> infer_instance

private def route (i j : Fin 5) : List (Option (Fin 6)) :=
  if i=0 then
    [some 0,none,some j.castSucc]++((List.finRange 5).filterMap fun k=>
      if k=0 ∨ k=j then none else some (some k.castSucc))++[some 5]
  else
    [some 0,some i.castSucc,none,some j.castSucc]++((List.finRange 5).filterMap fun k=>
      if k=0 ∨ k=i ∨ k=j then none else some (some k.castSucc))++[some 5]

private theorem verified (i j : Fin 5) (ordered : i<j) :
    Detour (q:=5) (some (0:Fin 6)) (some 5) (route i j) (edge i j) := by
  have audit : ∀ i j : Fin 5,i<j →
      Detour (q:=5) (some (0:Fin 6)) (some 5) (route i j) (edge i j) := by decide +kernel
  exact audit i j ordered

theorem extend {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (complete : ∀ a b,a≠b → G.Adj (Q.vertex a) (Q.vertex b))
    (i j : Fin 5) (ordered : i<j) (z : Exterior P Q apart)
    (first : G.Adj (Q.vertex i.castSucc) z.val.val) (last : G.Adj (Q.vertex j.castSucc) z.val.val) :
    OutsideExtension P Q := by
  let label (a : Option (Fin 6)) : V := a.elim z.val.val Q.vertex
  have once : Function.Injective label := by
    intro a b same
    cases a with
    | none => cases b with
      | none => rfl
      | some b => exact (z.property b (Subtype.ext same.symm)).elim
    | some a => cases b with
      | none => exact (z.property a (Subtype.ext same)).elim
      | some b => exact congrArg some (Q.injective same)
  have off (a : Fin (p+1)) (b : Option (Fin 6)) : P.vertex a≠label b := by
    cases b with
    | none => exact z.val.property a
    | some k => exact apart a k
  refine Odd35LocalRoute.extend G P Q label once off (some 0) (some 5) rfl rfl
    (route i j) (edge i j) (verified i j ordered) ?_
  intro a b hit
  cases a with
  | none => cases b with
    | none => exact hit.elim
    | some b =>
      rcases hit with rfl|rfl
      exact first.symm
      exact last.symm
  | some a => cases b with
    | none =>
      rcases hit with rfl|rfl
      exact first
      exact last
    | some b => exact complete a b hit

#print axioms extend
end Erdos556External.C32CompleteFiveRoute
