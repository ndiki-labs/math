module
import all Erdos556External.ClosureContactProfiles

/-! Private necessary three-position classification. Universal finite
propositions proved by kernel reduction. No graph enumeration, no script
output admitted as a proof. Fidelity and geometric consumers are separate.+-/
namespace Erdos556External.ShortTailProfiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 256
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 0

def pack3 (x y z : Bool) : Nat := (if x then 4 else 0)+(if y then 2 else 0)+(if z then 1 else 0)
def covers3 (x y z : Bool) : Prop := (x || y)=true ∧ (y || z)=true
instance (x y z : Bool) : Decidable (covers3 x y z) := by unfold covers3;infer_instance

theorem direct_profiles : ∀ u0 u1 u2 a0 a1 a2 b0 b1 b2 : Bool,
    covers3 u0 u1 u2 → covers3 a0 a1 a2 → covers3 b0 b1 b2 →
    (u0 && a0)=false → (u1 && a1)=false → (u2 && a2)=false →
    (u0 && b0)=false → (u1 && b1)=false → (u2 && b2)=false →
    (pack3 u0 u1 u2=2 ∧ pack3 a0 a1 a2=5 ∧ pack3 b0 b1 b2=5) ∨
    (pack3 u0 u1 u2=5 ∧ pack3 a0 a1 a2=2 ∧ pack3 b0 b1 b2=2) := by decide

theorem singleton_profiles : ∀ u0 u1 u2 a0 a1 a2 b0 b1 b2 : Bool,
    covers3 u0 u1 u2 → covers3 a0 a1 a2 → covers3 b0 b1 b2 →
    u1=true → a1=true → b1=true →
    (u0 && a0)=false → (u2 && a2)=false →
    (u0 && b0)=false → (u2 && b2)=false →
    (u0 || a2)=true → (a0 || u2)=true →
    (u0 || b2)=true → (b0 || u2)=true →
    (pack3 u0 u1 u2=2 ∧ pack3 a0 a1 a2=7 ∧ pack3 b0 b1 b2=7) ∨
    (pack3 u0 u1 u2=7 ∧ pack3 a0 a1 a2=2 ∧ pack3 b0 b1 b2=2) := by decide

theorem decode3 : ∀ x y z : Bool,
    (pack3 x y z=2 → x=false ∧ y=true ∧ z=false) ∧
    (pack3 x y z=5 → x=true ∧ y=false ∧ z=true) ∧
    (pack3 x y z=7 → x=true ∧ y=true ∧ z=true) := by decide

end Erdos556External.ShortTailProfiles
