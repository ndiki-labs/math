module
import all Odd70RampLateAdvance

/-! Christian Hissibini, private. The selected numerical long-detour
inequalities for the actual exterior path advance at m=70,71. -/
namespace Erdos556External.Odd70RampLateQualified

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd70RampLateAdvance
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem row703 : verify 70 3=true := by decide +kernel
private theorem row704 : verify 70 4=true := by decide +kernel
private theorem row705 : verify 70 5=true := by decide +kernel
private theorem row713 : verify 71 3=true := by decide +kernel
private theorem row714 : verify 71 4=true := by decide +kernel
private theorem row715 : verify 71 5=true := by decide +kernel

theorem extend {V : Type} [Fintype V] {m sectors p δ : Nat} (G : SimpleGraph V)
    (lower : 70≤m) (upper : m≤71) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5) (last : p≤2*m-2)
    (stock : degreeFloor m sectors≤δ) (density : Fintype.card V+surplus sectors≤4*δ)
    (ambient : 4*m-4≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<8*sectors+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 17≤p) : Extends P := by
  have checked : verify m sectors=true := by
    rcases (show m=70 ∨ m=71 by omega) with rfl|rfl <;> rcases choice with rfl|rfl|rfl
    · exact row703
    · exact row704
    · exact row705
    · exact row713
    · exact row714
    exact row715
  exact Odd70RampLateAdvance.«extends» G lower choice last stock density ambient minimum connected checked P long

#check extend
#print axioms extend
end Erdos556External.Odd70RampLateQualified
