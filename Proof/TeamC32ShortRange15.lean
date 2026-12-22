module
import all C32ExtendedShortConnectivity
import all TeamC32ShortBook

/-! Exact short-path budgets beyond the first twelve edges of the C32 schedule. -/
namespace Erdos556External.TeamC32ShortRange15

open SimpleGraph Erdos556.OddWindows
open TwoPathExtension (degree)
open TeamC32ShortBook (stock links)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def delta (s : Nat) : Nat := stock s-1
def margin (s : Nat) : Nat := 4*stock s-s-3
def fan (s p : Nat) : Nat :=
  if s-1-(p+1)<4*(delta s-(p+2)/2) ∧ p+6<delta s then 3 else 4

def Ready (s p : Nat) : Prop :=
  p+fan s p+3<delta s ∧
  s-1-(p+1)<(fan s p+1)*(delta s-(p+2)/2) ∧
  ((p+1<links s-1 ∧ (p+2)/2+(p+3-margin s)≤delta s) ∨
    2*p+4<links s-1+margin s)

instance (s p : Nat) : Decidable (Ready s p) := by
  unfold Ready
  infer_instance

theorem covered (s : Fin 126) (start : 64≤s.val) {p : Nat}
    (low : 13≤p) (roof : p≤15) : Ready s.val p := by
  rcases (show p=13 ∨ p=14 ∨ p=15 by omega) with rfl|rfl|rfl
  · have all : ∀ j : Fin 126,64≤j.val → Ready j.val 13 := by decide +kernel
    exact all s start
  · have all : ∀ j : Fin 126,64≤j.val → Ready j.val 14 := by decide +kernel
    exact all s start
  have all : ∀ j : Fin 126,64≤j.val → Ready j.val 15 := by decide +kernel
  exact all s start

theorem extend {V : Type} [Fintype V] (G : SimpleGraph V) (s : Fin 126)
    (start : 64≤s.val) (order : Fintype.card V+1=s.val)
    (minimum : ∀ v,stock s.val-1≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<links s.val-1 → (G.induce Dᶜ).Connected)
    {p : Nat} (P : Path G.Adj (p+1)) (low : 13≤p) (roof : p≤15) :
    C36PathGrowth.ExtendsShort P := by
  obtain ⟨space,fanCount,guard⟩ := covered s start low roof
  have counted : Fintype.card V-(p+1)<(fan s.val p+1)*(delta s.val-(p+2)/2) := by
    rw [show Fintype.card V=s.val-1 by omega]
    exact fanCount
  have dense : Fintype.card V+margin s.val≤4*delta s.val := by
    have stockMargin := TeamC32SeedProfileAudit.raw_margin s start
    change s.val+4≤4*stock s.val at stockMargin
    unfold margin delta
    omega
  rcases guard with ⟨cut,room⟩|budget
  · exact C32ExtendedShortConnectivity.extend_of_cut G minimum space counted room dense cut connected P (by omega)
  exact C32ExtendedShortConnectivity.extend_of_budget G minimum space counted dense budget connected P (by omega)

theorem boundary : Ready 100 15 := by decide +kernel

#check extend
#print axioms covered
#print axioms extend
#print axioms boundary
end Erdos556External.TeamC32ShortRange15
