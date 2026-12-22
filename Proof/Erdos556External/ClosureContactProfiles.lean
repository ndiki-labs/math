module
import Std

/-! Private #556, Christian Hissibini. Finite local CONTACT classification,
not graph enumeration. The coverage theorem quantifies over all12 actual
Boolean inputs and all4 singleton indices, then kernel reduction checks
it. Faithful recruitment from graph adjacency and geometric consumers
remain separate OPEN obligations. Candidate, not admitted.
Exploratory row descriptor SHA256: 88ab0fb4fa7222869664b2fe84ecc46f5c66d6ca51cac527676a5dac41a78fcc
-/
namespace Erdos556External.ClosureContactProfiles
set_option autoImplicit false

def bit (b0 b1 b2 b3 : Bool) (i : Fin 4) : Bool :=
  if i.val=0 then b0 else if i.val=1 then b1 else if i.val=2 then b2 else b3

def encode (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 8 else 0)+(if b1 then 4 else 0)+(if b2 then 2 else 0)+(if b3 then 1 else 0)

def covers_path (b0 b1 b2 b3 : Bool) : Prop :=
  (b0 || b1)=true ∧ (b1 || b2)=true ∧ (b2 || b3)=true

instance (b0 b1 b2 b3 : Bool) : Decidable (covers_path b0 b1 b2 b3) := by
  unfold covers_path
  infer_instance

set_option maxRecDepth 8192 in
set_option maxSynthPendingDepth 256 in
set_option synthInstance.maxSize 100000 in
set_option maxHeartbeats 0 in
theorem singleton_profiles_exhaustive :
    ∀ (u0 u1 u2 u3 a0 a1 a2 a3 b0 b1 b2 b3 : Bool) (z : Fin 4),
      covers_path u0 u1 u2 u3 → covers_path a0 a1 a2 a3 → covers_path b0 b1 b2 b3 →
      (bit u0 u1 u2 u3 z && bit a0 a1 a2 a3 z)=true →
      (bit u0 u1 u2 u3 z && bit b0 b1 b2 b3 z)=true →
      (∀ i : Fin 4,(bit u0 u1 u2 u3 i && bit a0 a1 a2 a3 i)=true ∨
        (bit u0 u1 u2 u3 i && bit b0 b1 b2 b3 i)=true → i=z) →
      (encode u0 u1 u2 u3=5 ∧ encode a0 a1 a2 a3=6 ∧ encode b0 b1 b2 b3=6 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=5 ∧ encode a0 a1 a2 a3=6 ∧ encode b0 b1 b2 b3=14 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=5 ∧ encode a0 a1 a2 a3=11 ∧ encode b0 b1 b2 b3=11 ∧ z.val=3) ∨
      (encode u0 u1 u2 u3=5 ∧ encode a0 a1 a2 a3=14 ∧ encode b0 b1 b2 b3=6 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=5 ∧ encode a0 a1 a2 a3=14 ∧ encode b0 b1 b2 b3=14 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=5 ∧ encode b0 b1 b2 b3=5 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=5 ∧ encode b0 b1 b2 b3=13 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=10 ∧ encode b0 b1 b2 b3=10 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=10 ∧ encode b0 b1 b2 b3=11 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=11 ∧ encode b0 b1 b2 b3=10 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=11 ∧ encode b0 b1 b2 b3=11 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=13 ∧ encode b0 b1 b2 b3=5 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=6 ∧ encode a0 a1 a2 a3=13 ∧ encode b0 b1 b2 b3=13 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=7 ∧ encode a0 a1 a2 a3=10 ∧ encode b0 b1 b2 b3=10 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=10 ∧ encode a0 a1 a2 a3=6 ∧ encode b0 b1 b2 b3=6 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=10 ∧ encode a0 a1 a2 a3=6 ∧ encode b0 b1 b2 b3=7 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=10 ∧ encode a0 a1 a2 a3=7 ∧ encode b0 b1 b2 b3=6 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=10 ∧ encode a0 a1 a2 a3=7 ∧ encode b0 b1 b2 b3=7 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=10 ∧ encode a0 a1 a2 a3=13 ∧ encode b0 b1 b2 b3=13 ∧ z.val=0) ∨
      (encode u0 u1 u2 u3=11 ∧ encode a0 a1 a2 a3=5 ∧ encode b0 b1 b2 b3=5 ∧ z.val=3) ∨
      (encode u0 u1 u2 u3=11 ∧ encode a0 a1 a2 a3=6 ∧ encode b0 b1 b2 b3=6 ∧ z.val=2) ∨
      (encode u0 u1 u2 u3=13 ∧ encode a0 a1 a2 a3=6 ∧ encode b0 b1 b2 b3=6 ∧ z.val=1) ∨
      (encode u0 u1 u2 u3=13 ∧ encode a0 a1 a2 a3=10 ∧ encode b0 b1 b2 b3=10 ∧ z.val=0) ∨
      (encode u0 u1 u2 u3=14 ∧ encode a0 a1 a2 a3=5 ∧ encode b0 b1 b2 b3=5 ∧ z.val=1) := by
  decide

theorem bit_eta (f : Fin 4 → Bool) (i : Fin 4) : bit (f 0) (f 1) (f 2) (f 3) i=f i := by
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by have := i.isLt;omega
  rcases cases with zero | one | two | three
  · have index : i=0 := Fin.ext zero
    subst i;rfl
  · have index : i=1 := Fin.ext one
    subst i;rfl
  · have index : i=2 := Fin.ext two
    subst i;rfl
  · have index : i=3 := Fin.ext three
    subst i;rfl

def codeBit (code : Nat) (i : Fin 4) : Bool := (code/(2^(3-i.val)))%2==1

set_option maxSynthPendingDepth 256 in
set_option synthInstance.maxSize 100000 in
theorem bit_eq_codeBit : ∀ (b0 b1 b2 b3 : Bool) (i : Fin 4),
    bit b0 b1 b2 b3 i=codeBit (encode b0 b1 b2 b3) i := by
  decide

#check singleton_profiles_exhaustive
end Erdos556External.ClosureContactProfiles
