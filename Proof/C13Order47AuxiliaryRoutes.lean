module
public meta import Lean.PrivateName
import all C13Order47OneHeptagon

/-! Christian Hissibini, private. The five or six retained auxiliaries
give the even routes used in the last two-pentagon attachment budget. -/
namespace Erdos556External.C13Order47AuxiliaryRoutes

open RamseyC9 C13BipartiteDefects
set_option autoImplicit false

macro "auxRow47%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "auxPath47%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

theorem even {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool)
    (A : Finset (Fin n)) (inSide : A⊆side part c) (h : Nat)
    (common : 2*h+5≤(side part (!c)).card)
    (good : ∀ z∈A,(defects H part c z).card≤h)
    {x y : Fin n} (xSide : x∈side part c) (ySide : y∈side part c) (different : x≠y)
    (xDegree : h+2≤H.degreeIn (sideList part (!c)) x)
    (yDegree : h+2≤H.degreeIn (sideList part (!c)) y)
    (j : Nat) (positive : 1≤j) (small : j≤4) (enough : j+2≤A.card) :
    Nonempty (H.SimplePath (2*(j+1)) x y) := by
  let P := (A.erase x).erase y
  have room : j≤P.card := by
    have a := (auxPath47% Erdos556External.C13TerminalShoreRoutes.erase_cost) A x
    have b := (auxPath47% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A.erase x) y
    change _≤P.card+1 at b
    omega
  have unpack (z : Fin n) (hz : z∈P) : z∈A ∧ z≠x ∧ z≠y := by
    obtain ⟨hy,rest⟩ := Finset.mem_erase.mp hz
    obtain ⟨hx,inA⟩ := Finset.mem_erase.mp rest
    exact ⟨inA,hx,hy⟩
  have row (z : Fin n) (hz : z∈P) :
      (side part (!c)).card≤H.degreeIn (sideList part (!c)) z+h := by
    have loss := good z (unpack z hz).1
    have h := (auxRow47% Erdos556External.C13BipartiteDefects.row_total) H part c z
    omega
  apply C13TerminalEvenRoutes.from_shore_pool H part c j positive x y xSide ySide different
    P room (fun z hz=>inSide (unpack z hz).1) (fun z hz=>(unpack z hz).2)
  · intro z hz
    have h := row z hz
    omega
  · intro z hz
    have h := row z hz
    omega
  intro u hu v hv
  have hU := row u hu
  have hV := row v hv
  omega

theorem even_full {n : Nat} (H : Graph n) (part : Fin n→Bool) (c : Bool)
    (A : Finset (Fin n)) (inSide : A⊆side part c) (h minimum : Nat)
    (common : 2*h+5≤(side part (!c)).card)
    (good : ∀ z∈A,(defects H part c z).card≤h) (room : 6≤A.card)
    (headroom : h+2≤minimum) (majority : (side part (!c)).card<2*minimum)
    {x y : Fin n} (xSide : x∈side part c) (ySide : y∈side part c) (different : x≠y)
    (xDegree : minimum≤H.degreeIn (sideList part (!c)) x)
    (yDegree : minimum≤H.degreeIn (sideList part (!c)) y) :
    ∀ l, 2≤l → l≤10 → l%2=0 → Nonempty (H.SimplePath l x y) := by
  intro l lo hi parity
  by_cases short : l=2
  · subst l
    exact (auxPath47% Erdos556External.C13TerminalShoreRoutes.short_path) H part c x y different (by omega)
  let j := l/2-1
  have length : l=2*(j+1) := by dsimp [j];omega
  rw [length]
  exact even H part c A inSide h common good xSide ySide different
    (headroom.trans xDegree) (headroom.trans yDegree) j (by dsimp [j];omega)
    (by dsimp [j];omega) (by dsimp [j];omega)

#print axioms even
#print axioms even_full
end Erdos556External.C13Order47AuxiliaryRoutes

