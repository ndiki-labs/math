module
import all Erdos556External.CoupledReturnProfiles291

/-! Private R70 exact geometric budget, Christian Hissibini. r85 seeded
closure: an odd seed of one/three edges and w=g-6/g-4 components, with
six/eight-edge packets. Keeps the SUM of both actual stocks for singleton
completion. Numerical consumer only; it does not recruit any graph data.
-/
namespace Erdos556External.CoupledSeedProfile291
open CoupledRecruitmentProfiles291 (g)
set_option autoImplicit false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem exact_budget {m p e w : Nat} (cap : g m p≤m) (eight : 8≤g m p)
    (guards : CoupledReturnProfiles291.PacketGuard m p)
    (odd : e=1 ∨ e=3) (window : w=g m p-6 ∨ w=g m p-4) :
    let target:=(2*m+1-2*w-e)/2
    e+2*target+2*w=2*m+1 ∧
      target≤CoupledReturnProfiles291.halfPath m p*CoupledReturnProfiles291.commonPackets m p ∧
      (target+CoupledReturnProfiles291.halfPath m p-1)/CoupledReturnProfiles291.halfPath m p+1≤w ∧
      target+w+1≤CoupledReturnProfiles291.margin m p false+CoupledReturnProfiles291.margin m p true := by
  have forest:=guards.2.2.2.2.2.1
  have components:=guards.2.2.2.2.2.2
  have stocks:=guards.2.2.1
  have choice:=guards.1
  unfold CoupledReturnProfiles291.gap at forest components
  rcases odd with rfl|rfl <;> rcases window with rfl|rfl <;>
    rcases choice with choice|choice <;> rw [choice] at forest components ⊢ <;> dsimp only <;> omega

#print axioms exact_budget
end Erdos556External.CoupledSeedProfile291
