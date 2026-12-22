module
public meta import Lean.PrivateName
import all C13TwoPentagonTerminalClosure
import all C13OppositeThresholdRoutes

/-! Christian Hissibini, private. Every prescribed terminal path is
recruited when the bipartition misses at most one edge. -/
namespace Erdos556External.C13Order47NearCompleteRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "exactRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "exactPair%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

theorem all_routes {m : Nat} (G : Graph m) (part : Fin m→Bool)
    (proper : ∀ x y, G.Adj x y → part x ≠ part y)
    (large : ∀ c, 8 ≤ (side part c).card)
    (defect : ∀ c, (side part c).card * (side part (!c)).card - G.edgeCount ≤ 1) :
    ∀ {x y : Fin m}, x≠y →
    (C13TerminalPentagonAnchors.ReturnOptions G x y) ∧
    ((∀ l, 2≤l → l≤10 → l%2=0 → Nonempty (G.SimplePath l x y)) ∨
      (∀ l, 5≤l → l≤9 → l%2=1 → Nonempty (G.SimplePath l x y))) := by
  classical
  have loss (c : Bool) (x : Fin m) (hx : x ∈ side part c) : (defects G part c x).card ≤ 1 := by
    have led := oriented G part proper c
    have own := Finset.single_le_sum (s := side part c)
      (fun (z : Fin m) _ => Nat.zero_le (defects G part c z).card) hx
    have cap := defect c
    omega
  have degree (c : Bool) (x : Fin m) (hx : x ∈ side part c) :
      (side part (!c)).card ≤ G.degreeIn (sideList part (!c)) x + 1 := by
    have exactCount := (exactRow% Erdos556External.C13BipartiteDefects.row_total) G part c x
    have one := loss c x hx
    omega
  intro x y different
  let c := part x
  have xIn : x ∈ side part c := (member part c x).mpr rfl
  by_cases shore : part y = c
  · have yIn := (member part c y).mpr shore
    have lengths (l : Nat) (lo : 2≤l) (hi : l≤10) (even : l%2=0) :
        Nonempty (G.SimplePath l x y) := by
      have oppositeRoom := large (!c)
      have dx := degree c x xIn
      have dy := degree c y yIn
      by_cases edge : l=2
      · subst l
        exact (exactPair% Erdos556External.C13TerminalShoreRoutes.short_path) G part c x y different (by omega)
      let U := (side part c).erase x |>.erase y
      let k := l/2-1
      have len : l=2*(k+1) := by dsimp [k];omega
      have kHigh : k≤4 := by dsimp [k];omega
      have room : k≤U.card := by
        have after := Finset.card_erase_of_mem xIn
        have before := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨different.symm,yIn⟩)
        change U.card=_ at before
        have floor := large c
        omega
      have usable {z : Fin m} (h : z∈U) : z∈side part c ∧ z≠x ∧ z≠y := by
        obtain ⟨zy,rest⟩ := Finset.mem_erase.mp h
        obtain ⟨zx,here⟩ := Finset.mem_erase.mp rest
        exact ⟨here,zx,zy⟩
      rw [len]
      apply C13TerminalEvenRoutes.from_shore_pool G part c k (by dsimp [k];omega)
        x y xIn yIn different U room (fun _ h => (usable h).1) (fun _ h => (usable h).2)
      · intro z hz
        have h := degree c z (usable hz).1
        omega
      · intro z hz
        have h := degree c z (usable hz).1
        omega
      intro z hz w hw
      have r := degree c z (usable hz).1
      have s := degree c w (usable hw).1
      omega
    exact ⟨Or.inl ⟨lengths 8 (by decide) (by decide) rfl,lengths 10 (by decide) (by decide) rfl⟩,
      Or.inl lengths⟩
  have onOther : part y = !c := by cases hc : c <;> cases hy : part y <;> simp_all
  have yIn := (member part (!c) y).mpr onOther
  have paths := C13OppositeThresholdRoutes.paths G part c (side part c) (Finset.Subset.refl _) 1 1
    ((by decide : 6≤8).trans (large c)) ((by decide : 3≤8).trans (large c))
    (large (!c)) (loss c) xIn yIn (loss (!c) y yIn)
  exact ⟨Or.inr (fun l lo hi odd => paths l (by omega) hi odd),
    Or.inr (fun l lo hi odd => paths l (by omega) (by omega) odd)⟩

#print axioms all_routes
end Erdos556External.C13Order47NearCompleteRoutes
