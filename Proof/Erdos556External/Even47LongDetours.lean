module
import all Erdos556External.Even47DetourMargins
import all Erdos556External.ExactLongDetours

/-! Christian Hissibini, private. Translate the checked finite even
margins to the common concrete long-detour argument. -/
namespace Erdos556External.Even47LongDetours

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourMargins
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {k p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (delta : k+5≤δ) (margin : Fintype.card V+21≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (long : 7≤q) (bounds : ∃ a,4≤a ∧ a≤6 ∧ first p q a ∧ second k p q a) :
    Extends P ∨ OutsideExtension P Q := by
  obtain ⟨a,low,high,firstMargin,secondMargin⟩ := bounds
  refine ExactLongDetours.extend G minimum P Q apart long ⟨a,low,high,?_,?_⟩
  · unfold first at firstMargin
    omega
  have transfer := Nat.mul_le_mul_left (a-4) delta
  rw [Nat.mul_add,Nat.mul_comm (a-4) 5] at transfer
  have leftScale : 4*δ+(a-4)*δ=a*δ := by
    rw [←Nat.add_mul,show 4+(a-4)=a by omega]
  have rightScale : 5*(a-4)+20=5*a := by
    have identity : 5*(a-4)+20=5*((a-4)+4) := by ring
    rw [identity,show (a-4)+4=a by omega]
  unfold second at secondMargin
  omega

#print axioms extend

end Erdos556External.Even47LongDetours
