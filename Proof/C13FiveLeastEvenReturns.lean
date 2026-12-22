module
public meta import Lean.PrivateName
import all C13FiveLeastDeficient
import all C13ShortMarkedPaths

/-! Christian Hissibini, private. Recruit all short even returns among
the five least deficient actual rows of either terminal shore. -/
namespace Erdos556External.C13FiveLeastEvenReturns

open RamseyC9 C13BipartiteDefects
open C13ShortMarkedPaths (Routes)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "leastProof%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13FiveLeastDeficient name.getId))
macro "leastShortUse%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))
macro "leastEvenRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem short {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (W : Finset (Fin n))
    (onShore : W⊆side part c) (room : 5≤W.card)
    (min : ∀ x∈W,(side part (!c)).card+3≤2*G.degreeIn (sideList part (!c)) x) :
    ∀ x∈W,∀ y∈W,x≠y → ∀ l,2≤l → l≤6 → l%2=0 → Nonempty (G.SimplePath l x y) := by
  classical
  intro x hx y hy ne l lo hi even
  have dx := min x hx
  have dy := min y hy
  by_cases few : l=2
  · subst l
    exact (leastShortUse% Erdos556External.C13TerminalShoreRoutes.short_path) G part c x y ne (by omega)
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
  have upper : k≤2 := by dsimp [k];omega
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

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (D : Nat)
    (room : 5≤(side part c).card)
    (spend : (∑ x∈side part c,(defects G part c x).card)≤D)
    (room3 : 2*(D/((side part c).card-4))+3≤(side part (!c)).card)
    (room4 : D/((side part c).card-4)+D/(side part c).card+4≤(side part (!c)).card) :
    ∃ W : Finset (Fin n),W⊆side part c ∧ W.card=5 ∧ Routes G W := by
  classical
  let S := side part c
  have roomS : 5≤S.card := room
  let losses (x : Fin n) := (defects G part c x).card
  let v := D/(S.card-4)
  let u := D/S.card
  let good := S.filter (fun x=>losses x≤v)
  have small : u≤v := Nat.div_le_div_left (Nat.sub_le _ _) (by omega)
  have bounds (z : Nat) (positive : 0<z) : D<(D/z+1)*z := by
    exact (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  have enough : 5≤good.card := (leastProof% Erdos556External.C13FiveLeastDeficient.count_good) S losses v D spend (bounds (S.card-4) (by omega))
  obtain ⟨z,zS,zFew⟩ := (leastProof% Erdos556External.C13FiveLeastDeficient.favorite) S losses u D spend (bounds S.card (by omega))
  have onGood : z∈good := Finset.mem_filter.mpr ⟨zS,zFew.trans small⟩
  have enoughRest : 4≤(good.erase z).card := by rw [Finset.card_erase_of_mem onGood];omega
  obtain ⟨rest,rSub,rCard⟩ := Finset.exists_subset_card_eq enoughRest
  let W := insert z rest
  have fresh : z∉rest := fun h=>(Finset.mem_erase.mp (rSub h)).1 rfl
  have wCard : W.card=5 := Finset.card_insert_of_notMem fresh |>.trans (congrArg (·+1) rCard)
  have inside : W⊆good := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|rest
    · exact eq.symm ▸ onGood
    exact (Finset.mem_erase.mp (rSub rest)).2
  have shore : W⊆S := inside.trans (Finset.filter_subset _ _)
  have row (x : Fin n) :
      G.degreeIn (sideList part (!c)) x+losses x=(side part (!c)).card :=
    (leastEvenRow% Erdos556External.C13BipartiteDefects.row_total) G part c x
  change 2*v+3≤_ at room3
  change v+u+4≤_ at room4
  have wide : W.card=5 ∧ ∃ pivot∈W,∀ y∈W,pivot≠y →
      (side part (!c)).card+4≤G.degreeIn (sideList part (!c)) pivot+G.degreeIn (sideList part (!c)) y := by
    refine ⟨wCard,z,Finset.mem_insert_self _ _,?_⟩
    intro y hy _
    have dy := (Finset.mem_filter.mp (inside hy)).2
    have rz := row z
    have ry := row y
    omega
  have minimum (x : Fin n) (hx : x∈W) :
      (side part (!c)).card+3≤2*G.degreeIn (sideList part (!c)) x := by
    have dx := (Finset.mem_filter.mp (inside hx)).2
    have rx := row x
    omega
  have longest := C13EightEdgeShore.paths G part c W shore (by omega)
    (fun x hx y hy _=>by have dx:=minimum x hx;have dy:=minimum y hy;omega) (.inr wide)
  have shorter := short G part c W shore (by omega) minimum
  refine ⟨W,shore,wCard,?_⟩
  intro x hx y hy ne l lo up even
  by_cases large : l=8
  · rw [large]
    exact longest x hx y hy ne
  exact shorter x hx y hy ne l lo (by omega) even

#print axioms paths
end Erdos556External.C13FiveLeastEvenReturns
