module
public meta import Lean.PrivateName
import all C13TwoTerminalWindows
import all C13Order45OppositeRoutes

/-! Christian Hissibini, private. Opposite-shore routes from two
physical deficit thresholds and an unused closing neighbor. -/
namespace Erdos556External.C13OppositeThresholdRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
set_option autoImplicit false
set_option maxRecDepth 16384

macro "thresholdRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "thresholdPath%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (U : Finset (Fin n)) (Uside : U⊆side part c) (lossA lossB : Nat)
    (enough : 6≤U.card) (endRoom : lossB+2≤U.card)
    (common : 2*lossA+6≤(side part (!c)).card)
    (good : ∀ u∈U,(defects G part c u).card≤lossA)
    {x y : Fin n} (hx : x∈U) (hy : y∈side part (!c)) (yLoss : (defects G part (!c) y).card≤lossB) :
    ∀ l,3≤l → l≤11 → l%2=1 → Nonempty (G.SimplePath l x y) := by
  classical
  let Y := neighbors G part (!c) y
  have allY : Y⊆side part c := by
    intro w hw
    simpa only [Bool.not_not] using (neighbors_spec.mp hw).1
  have bound : (side part c).card≤Y.card+lossB := by
    have eq := (thresholdRow% Erdos556External.C13BipartiteDefects.row_total) G part (!c) y
    have deg := neighbors_card G part (!c) y
    change G.degreeIn (sideList part (!!c)) y+(defects G part (!c) y).card=(side part (!!c)).card at eq
    rw [Bool.not_not] at eq deg
    change Y.card=_ at deg
    omega
  have combined : (U∪Y).card≤(side part c).card := Finset.card_le_card (Finset.union_subset Uside allY)
  have exact := Finset.card_union_add_card_inter U Y
  have two : 2≤(U∩Y).card := by omega
  have existsLast : ((U∩Y).erase x).Nonempty := by
    apply Finset.card_pos.mp
    have room := (thresholdPath% Erdos556External.C13TerminalShoreRoutes.erase_cost) (U∩Y) x
    omega
  obtain ⟨last,hLast⟩ := existsLast
  obtain ⟨lastDistinct,inBoth⟩ := Finset.mem_erase.mp hLast
  obtain ⟨lastHere,lastY⟩ := Finset.mem_inter.mp inBoth
  have ends : G.Adj last y := G.symmetric (neighbors_spec.mp lastY).2
  let P := (U.erase x).erase last
  have available : 4≤P.card := by
    have once := (thresholdPath% Erdos556External.C13TerminalShoreRoutes.erase_cost) U x
    have twice := (thresholdPath% Erdos556External.C13TerminalShoreRoutes.erase_cost) (U.erase x) last
    change _≤P.card+1 at twice
    omega
  have includes (u : Fin n) (hu : u∈P) : u∈U ∧ u≠x ∧ u≠last := by
    obtain ⟨a,h⟩ := Finset.mem_erase.mp hu
    obtain ⟨b,c⟩ := Finset.mem_erase.mp h
    exact ⟨c,b,a⟩
  have pair (u : Fin n) (hu : u∈U) (v : Fin n) (hv : v∈U) :
      (side part (!c)).card+6≤
        G.degreeIn (sideList part (!c)) u+G.degreeIn (sideList part (!c)) v := by
    have gu := good u hu
    have gv := good v hv
    have eu := (thresholdRow% Erdos556External.C13BipartiteDefects.row_total) G part c u
    have ev := (thresholdRow% Erdos556External.C13BipartiteDefects.row_total) G part c v
    omega
  intro l lo hi parity
  let j := (l-3)/2
  have count : l=2*(j+1)+1 := by dsimp [j];omega
  have jFit : j≤4 := by dsimp [j];omega
  rw [count]
  apply C13FreshCommonNeighbours.from_shore_pool G part c j x last y (Uside hx) (Uside lastHere)
    hy lastDistinct.symm ends P (jFit.trans available) (fun u hu=>Uside (includes u hu).1)
    (fun u hu=>(includes u hu).2)
  · have h := pair x hx last lastHere
    omega
  · intro z hz
    have h := pair x hx z (includes z hz).1
    omega
  · intro z hz
    have h := pair z (includes z hz).1 last lastHere
    omega
  intro u hu v hv
  have h := pair u (includes u hu).1 v (includes v hv).1
  omega

#print axioms paths
end Erdos556External.C13OppositeThresholdRoutes
