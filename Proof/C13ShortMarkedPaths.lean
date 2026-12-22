module
public meta import Lean.PrivateName
import all C13Order45PurePentagons

/-! Christian Hissibini, private. Low-deficit rows in a terminal
bipartition provide all even returns from two to eight edges. -/
namespace Erdos556External.C13ShortMarkedPaths

open RamseyC9 C13BipartiteDefects
set_option autoImplicit false
set_option maxRecDepth 16384

macro "shortMarkedUse%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

abbrev Routes {n : Nat} (G : Graph n) (W : Finset (Fin n)) : Prop :=
  ∀ x∈W,∀ y∈W,x≠y → ∀ l,2≤l → l≤8 → l%2=0 → Nonempty (G.SimplePath l x y)

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (W : Finset (Fin n))
    (onShore : W⊆side part c) (room : 5≤W.card)
    (min : ∀ x∈W,(side part (!c)).card+4≤2*G.degreeIn (sideList part (!c)) x) :
    Routes G W := by
  classical
  intro x hx y hy ne l lo hi even
  have dx := min x hx
  have dy := min y hy
  by_cases few : l=2
  · subst l
    exact (shortMarkedUse% Erdos556External.C13TerminalShoreRoutes.short_path) G part c x y ne (by omega)
  let spare := (W.erase x).erase y
  have leftCount : (W.erase x).card=W.card-1 := Finset.card_erase_of_mem hx
  have remaining : y∈W.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
  have rightCount : spare.card=(W.erase x).card-1 := Finset.card_erase_of_mem remaining
  have indices (z : Fin n) (hz : z∈spare) : z∈W ∧ z≠x ∧ z≠y := by
    obtain ⟨zy,h⟩ := Finset.mem_erase.mp hz
    obtain ⟨zx,on⟩ := Finset.mem_erase.mp h
    exact ⟨on,zx,zy⟩
  let k := l/2-1
  have length : l=2*(k+1) := by dsimp [k];omega
  have lower : 1≤k := by dsimp [k];omega
  have upper : k≤3 := by dsimp [k];omega
  have spareRoom : k≤spare.card := by omega
  rw [length]
  apply C13TerminalEvenRoutes.from_shore_pool G part c k lower x y (onShore hx) (onShore hy)
    ne spare spareRoom (fun z hz=>onShore (indices z hz).1) (fun z hz=>(indices z hz).2)
  · intro z hz
    have dz := min z (indices z hz).1
    omega
  · intro z hz
    have dz := min z (indices z hz).1
    omega
  intro u hu v hv
  have du := min u (indices u hu).1
  have dv := min v (indices v hv).1
  omega

#print axioms paths
end Erdos556External.C13ShortMarkedPaths
