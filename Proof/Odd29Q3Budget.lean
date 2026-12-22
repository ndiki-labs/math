module
import all Odd29Q3ContactData
import all Odd29BlockPartition

namespace Erdos556External.Odd29Q3Budget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Odd29ContactRoutes Odd29ContactBlocks Odd29BlockPartition
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem one_chord {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin 4→V) (long : 10 ≤ p)
    (four : ∀ start,(block G P W start 4).card≤4)
    (five : ∀ start,(block G P W start 5).card≤6) :
    (∑ r : Fin 4,contacts P (W r))≤p+3 := by
  by_cases remainder : (p+1)%4=1
  · have fit : p+1 ≤ 5*1+4*((p+1-5)/4) := by omega
    have bound := two_lengths G P W (w₁:=5) (w₂:=4)
      (k₁:=1) (k₂:=(p+1-5)/4) (by decide) (by decide) fit five four
    omega
  have fit : p+1 ≤ 4*((p+4)/4)+5*0 := by omega
  have bound := two_lengths G P W (w₁:=4) (w₂:=5)
    (k₁:=(p+4)/4) (k₂:=0) (by decide) (by decide) fit four five
  omega

theorem two_chords {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin 4→V) (long : 11 ≤ p)
    (four : ∀ start,(block G P W start 4).card≤4)
    (five : ∀ start,(block G P W start 5).card≤4) :
    (∑ r : Fin 4,contacts P (W r))≤p+1 := by
  let b := (p+1)%4
  let a := (p+1-5*b)/4
  have small : b < 4 := Nat.mod_lt _ (by decide)
  have allowed : 5*b ≤ p+1 := by
    have options : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
    rcases options with eq|eq|eq|eq <;> dsimp [b] at eq <;> omega
  have exactSize : 4*a+5*b=p+1 := by dsimp [a,b];dsimp [b] at allowed;omega
  have bound := two_lengths G P W (w₁:=4) (w₂:=5)
    (k₁:=a) (k₂:=b) (by decide) (by decide) (by omega) four five
  omega

theorem fan_with_gap {V : Type u} {p w quota : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin 4→V) (positive : 0 < w)
    (stock : ∀ start,(block G P W start w).card≤quota)
    (length : p+1 ≤ w*((p+w)/w)) :
    (∑ r : Fin 4,contacts P (W r))≤quota*((p+w)/w) := by
  simpa [Nat.mul_comm] using
    (two_lengths G P W (w₁:=w) (w₂:=w) (k₁:=(p+w)/w) (k₂:=0)
      positive positive (by simpa using length) stock stock)

#print axioms one_chord
#print axioms two_chords
#print axioms fan_with_gap
end Erdos556External.Odd29Q3Budget
