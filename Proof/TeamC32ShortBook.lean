module
import all C32ShortConnectivity
import all TeamC32SeedProfileAudit

/-! Check that the two short-path arguments cover every regular order of
the proposed C32 cap schedule with its actual degree and connectivity. -/
namespace Erdos556External.TeamC32ShortBook

open SimpleGraph Erdos556.OddWindows
open TwoPathExtension (degree)
set_option autoImplicit false

private def linkRows : Array Nat := #[15, 14, 15, 15, 15, 16, 15, 15, 15, 16, 17, 17, 17, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 19, 18, 18, 18, 19, 18, 18, 18, 19, 18, 18, 18, 19, 18, 18, 18, 19, 18, 18, 18, 19, 18, 18, 18, 19, 18]

abbrev stock := TeamC32SeedProfileAudit.stock
def links (s : Nat) : Nat := linkRows[s-64]?.getD 0

theorem covered (s : Fin 126) (start : 64≤s.val) :
    23≤stock s.val ∧ s.val+4≤4*stock s.val ∧
      (15≤links s.val ∨ 28<(links s.val-1)+(4*stock s.val-s.val-3)) := by
  have all : ∀ j : Fin 126,64≤j.val →
      23≤stock j.val ∧ j.val+4≤4*stock j.val ∧
        (15≤links j.val ∨ 28<(links j.val-1)+(4*stock j.val-j.val-3)) := by
    decide +kernel
  exact all s start

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 126)
    (start : 64≤s.val) (order : Fintype.card V+1=s.val)
    (minimum : ∀ v,stock s.val-1≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<links s.val-1 → (G.induce Dᶜ).Connected)
    {p : Nat} (P : Path G.Adj (p+1)) (pLong : 3≤p) (roof : p≤12) :
    C36PathGrowth.ExtendsShort P := by
  obtain ⟨dLow,surplus,cut|payment⟩ := covered s start
  · exact C32ShortConnectivity.extend_of_cut G minimum (by omega)
      (margin:=1) (by decide) (by omega) (by omega) connected P pLong roof
  let margin := 4*stock s.val-s.val-3
  have room : 1≤margin := by dsimp [margin];omega
  have dense : Fintype.card V+margin≤4*(stock s.val-1) := by dsimp [margin];omega
  have budget : 2*p+4<links s.val-1+margin := by dsimp [margin];omega
  exact C32ShortConnectivity.extend_of_budget G minimum (by omega)
    room dense budget connected P pLong roof

#check covered
#check extend
#print axioms covered
#print axioms extend
end Erdos556External.TeamC32ShortBook
