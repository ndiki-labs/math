module
public meta import Lean.PrivateName
import all Odd36FiveDetourPlans
import all Odd36FiveDetourMissing
import all Odd39FiveDetour

namespace Erdos556External.Odd36FiveDetourRoutes

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd36FiveDetourPlans
open scoped Classical
set_option autoImplicit false
universe u

macro "sixOutside%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour
    `Erdos556External.Odd39FiveDetour.outside_detour_from_order))

theorem insert {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (D : Plan) (free : ∀ e∈D.need,e∉Odd36FiveDetourMissing.missing G Q)
    {a b : Fin 6} {order : List (Option (Fin 6))} (valid : OrderValid D a b order)
    (w : Exterior P Q apart) (first : G.Adj (Q.vertex a) w.val.val)
    (last : G.Adj (Q.vertex b) w.val.val) : OutsideExtension P Q := by
  obtain ⟨sz,once,head,tail,each⟩ := valid
  let f (i : Fin 7) := item order i.val
  have injective : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    have iRoom : i.val<order.length := by omega
    have jRoom : j.val<order.length := by omega
    have same : order[i.val]=order[j.val] := by
      simpa only [f,item,getElem?_pos order i.val iRoom,getElem?_pos order j.val jRoom,
        Option.getD_some] using eq
    exact once.eq_of_getElem_eq iRoom jRoom same
  apply sixOutside% G P Q apart w f injective head tail
  intro i
  have row := each i
  change allowed D a b (f i.castSucc) (f i.succ) at row
  have indexDifferent : i.castSucc≠i.succ := by
    intro eq
    have hit := congrArg (fun j : Fin 7=>j.val) eq
    change i.val=i.val+1 at hit
    omega
  cases hx : f i.castSucc with
  | none =>
    cases hy : f i.succ with
    | none => exact (indexDifferent (injective (hx.trans hy.symm))).elim
    | some y =>
      have either : y=a ∨ y=b := by simpa only [hx,hy,allowed] using row
      exact either.elim (fun eq=>eq.symm ▸ first.symm) (fun eq=>eq.symm ▸ last.symm)
  | some x =>
    cases hy : f i.succ with
    | none =>
      have either : x=a ∨ x=b := by simpa only [hx,hy,allowed] using row
      exact either.elim (fun eq=>eq.symm ▸ first) (fun eq=>eq.symm ▸ last)
    | some y =>
      have ne : x≠y := fun eq=>indexDifferent (injective (hx.trans ((congrArg some eq).trans hy.symm)))
      have allowedCore : coreAllowed D x y := by simpa only [hx,hy,allowed] using row
      exact Odd36FiveDetourMissing.core G Q D free ne allowedCore

#print axioms insert
end Erdos556External.Odd36FiveDetourRoutes
