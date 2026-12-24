module
import all Erdos556External.CoupledReturnProfiles291ShardBase
import all Erdos556External.CoupledReturnProfiles291Shard0
import all Erdos556External.CoupledReturnProfiles291Shard1
import all Erdos556External.CoupledReturnProfiles291Shard2
import all Erdos556External.CoupledReturnProfiles291Shard3
import all Erdos556External.CoupledReturnProfiles291Shard4
import all Erdos556External.CoupledReturnProfiles291Shard5
import all Erdos556External.CoupledReturnProfiles291Shard6
import all Erdos556External.CoupledReturnProfiles291Shard7
import all Erdos556External.CoupledReturnProfiles291Shard8
import all Erdos556External.CoupledReturnProfiles291Shard9
import all Erdos556External.CoupledReserve291
import all Erdos556External.CoupledRecruitmentProfiles291
import all Erdos556External.TailVariableWindows

/-! Private R70 necessary reflected return budgets, Christian Hissibini.
Contract fixed before sources in R70-RETURN-CERTIFICATE-CONTRACT.md.
Only free0/free1/h are candidate data. All calls, maxima and packet counts
are definitions. Ordinary kernel decide checks a Boolean grid; soundness
then gives ALL actual index guards. No graph enumeration, native_decide,
script premise or stronger mark. The SAMEg/rho/R0 are qualified recruitment
parameters of the SAMEm,p. Full real cut is never restricted to this view.
Consumer actual return/window/forest closure -> CoupledOddBand291, OPEN.
-/
namespace Erdos556External.CoupledReturnProfiles291
open Erdos556 ReserveWindow798 BinomialCertificates
open SourceParityAttachments798 (cliqueCeiling)
open CoupledRecruitmentProfiles291 (g rho R0 Admissible)
set_option autoImplicit false
set_option maxRecDepth 65536

set_option maxHeartbeats 0

private def blockCode : Nat → Nat → Nat → Nat
  | 0 => Erdos556External.CoupledReturnProfiles291Shard0.codeBlock
  | 1 => Erdos556External.CoupledReturnProfiles291Shard1.codeBlock
  | 2 => Erdos556External.CoupledReturnProfiles291Shard2.codeBlock
  | 3 => Erdos556External.CoupledReturnProfiles291Shard3.codeBlock
  | 4 => Erdos556External.CoupledReturnProfiles291Shard4.codeBlock
  | 5 => Erdos556External.CoupledReturnProfiles291Shard5.codeBlock
  | 6 => Erdos556External.CoupledReturnProfiles291Shard6.codeBlock
  | 7 => Erdos556External.CoupledReturnProfiles291Shard7.codeBlock
  | 8 => Erdos556External.CoupledReturnProfiles291Shard8.codeBlock
  | 9 => Erdos556External.CoupledReturnProfiles291Shard9.codeBlock
  | _ => fun _ _ => 0

def code (m p : Nat) : Nat :=
  let i := m-291
  blockCode (i/41) (i%41) (p-2*m)
def free (m p : Nat) (side : Bool) := if side then (code m p/4096)%4096 else code m p%4096
def halfPath (m p : Nat) := code m p/(4096*4096)
def sideOrder (m p : Nat) (side : Bool) := if side then (8*m-p+1)/2 else 5*m-p
def baseline (m p : Nat) (side : Bool) := sideOrder m p side-R0 m p
def gap (m p : Nat) := 2*m+1-2*g m p
def pathOrder (m n D : Nat) := min (TailVariableWindows.q m n) (2*D)
def initial (m p : Nat) (side : Bool) := pathOrder m (free m p side) (gap m p)-gap m p
def order (m p : Nat) (b : Bool → Nat) (omissions : Nat) := min (g m p-omissions) (b false+b true+1)
def callGap (m p : Nat) (b : Bool → Nat) (omissions : Nat) := 2*m+1-2*order m p b omissions
def callInput (m p : Nat) (b : Bool → Nat) (omissions : Nat) (side : Bool) :=
  sideOrder m p side-(order m p b omissions-1-b (!side))
def callOrder (m p : Nat) (b : Bool → Nat) (omissions : Nat) (side : Bool) :=
  pathOrder m (callInput m p b omissions side) (callGap m p b omissions)
def derive (m p : Nat) (b : Bool → Nat) (omissions : Nat) (side : Bool) :=
  callOrder m p b omissions side-callGap m p b omissions
def stage (m p : Nat) : Nat → (Bool → Nat) × (Bool → Nat)
  | 0 => let red:=derive m p (initial m p) 2; (red,derive m p red 4)
  | i+1 =>
    let old:=stage m p i
    let red:=fun side=>max (old.1 side) (derive m p old.2 2 side)
    (red,fun side=>max (old.2 side) (derive m p red 4 side))
def margin (m p : Nat) (side : Bool) := min ((stage m p 3).1 side) ((stage m p 3).2 side)
def packets (m p : Nat) (side : Bool) := (margin m p side-3*halfPath m p-8)/(halfPath m p+1)
def commonPackets (m p : Nat) := (packets m p false+packets m p true+1)/2

def LatePathGuard (m n D : Nat) : Prop :=
  m+2≤pathOrder m n D ∧ pathOrder m n D≤2*m+1 ∧
  max (2*pathOrder m n D-1) (2*m+pathOrder m n D/2)≤n ∧
  D<pathOrder m n D ∧ pathOrder m n D≤2*D
instance (m n D : Nat) : Decidable (LatePathGuard m n D) := inferInstanceAs (Decidable (_ ∧ _))

def CallGuard (m p : Nat) (b : Bool → Nat) (omissions : Nat) : Prop :=
  6≤order m p b omissions ∧
  ∀ side : Bool,LatePathGuard m (callInput m p b omissions side) (callGap m p b omissions)
instance (m p : Nat) (b : Bool → Nat) (omissions : Nat) : Decidable (CallGuard m p b omissions) :=
  inferInstanceAs (Decidable (_ ∧ _))

def ReserveGuard (m p : Nat) : Prop :=
  g m p≤m ∧ ∀ side : Bool,R0 m p≤sideOrder m p side ∧
    CoupledReserve291.Valid (g m p) (baseline m p side) (free m p side)
      (CoupledReserve291.ordinaryMarked m (rho m p) (R0 m p))
      (CoupledReserve291.pivotMarked m (rho m p) (R0 m p))
instance (m p : Nat) : Decidable (ReserveGuard m p) := inferInstanceAs (Decidable (_ ∧ _))

def InitialGuard (m p : Nat) : Prop := ∀ side : Bool,
  26≤pathOrder m (free m p side) (gap m p) ∧
  4*m+9≤5*pathOrder m (free m p side) (gap m p) ∧
  pathOrder m (free m p side) (gap m p)≤2*m+1 ∧
  max (2*pathOrder m (free m p side) (gap m p)-1)
    (2*m+pathOrder m (free m p side) (gap m p)/2)≤free m p side ∧
  gap m p<pathOrder m (free m p side) (gap m p) ∧
  pathOrder m (free m p side) (gap m p)≤2*gap m p ∧ 4 ≤ initial m p side
instance (m p : Nat) : Decidable (InitialGuard m p) := inferInstanceAs (Decidable (∀ side : Bool,_))

def WindowGuard (m p : Nat) : Prop :=
  CallGuard m p (initial m p) 2 ∧
  (∀ i : Fin 4,CallGuard m p (stage m p i.val).1 4) ∧
  (∀ i : Fin 3,CallGuard m p (stage m p i.val).2 2)
instance (m p : Nat) : Decidable (WindowGuard m p) := inferInstanceAs (Decidable (_ ∧ _))

def PacketGuard (m p : Nat) : Prop :=
  (halfPath m p=3 ∨ halfPath m p=4) ∧
  (∀ side : Bool,g m p-5≤(stage m p 3).1 side ∧ g m p-3≤(stage m p 3).2 side ∧
    3*halfPath m p+8≤margin m p side) ∧
  m+1≤margin m p false+margin m p true ∧
  gap m p+13≤2*min (margin m p false) (margin m p true) ∧
  gap m p+11≤sideOrder m p false-(9*m+4)/5 ∧
  gap m p+11≤2*halfPath m p*commonPackets m p ∧
  (gap m p+10+2*halfPath m p)/(2*halfPath m p)+1≤g m p-6
instance (m p : Nat) : Decidable (PacketGuard m p) := inferInstanceAs (Decidable (_ ∧ _))

def Guard (m p : Nat) : Prop := ReserveGuard m p ∧ InitialGuard m p ∧ WindowGuard m p ∧ PacketGuard m p
instance (m p : Nat) : Decidable (Guard m p) := inferInstanceAs (Decidable (_ ∧ _))

private def Block (b : Nat) : Prop := ∀ i : Fin 41,∀ j : Fin 85,
  let m:=291+41*b+i.val
  let p:=2*m+j.val
  Admissible m p → Guard m p

private theorem stage_transfer (m p i : Nat) :
    stage m p i = Erdos556External.CoupledReturnProfiles291ShardBase.stage (code m p) m p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [stage, Erdos556External.CoupledReturnProfiles291ShardBase.stage, ih] <;> rfl

private theorem guard_transfer (m p : Nat) :
    Guard m p = Erdos556External.CoupledReturnProfiles291ShardBase.Guard (code m p) m p := by
  unfold Guard Erdos556External.CoupledReturnProfiles291ShardBase.Guard ReserveGuard Erdos556External.CoupledReturnProfiles291ShardBase.ReserveGuard
    InitialGuard Erdos556External.CoupledReturnProfiles291ShardBase.InitialGuard WindowGuard Erdos556External.CoupledReturnProfiles291ShardBase.WindowGuard
    PacketGuard Erdos556External.CoupledReturnProfiles291ShardBase.PacketGuard
  unfold commonPackets Erdos556External.CoupledReturnProfiles291ShardBase.commonPackets packets Erdos556External.CoupledReturnProfiles291ShardBase.packets margin Erdos556External.CoupledReturnProfiles291ShardBase.margin
  simp only [stage_transfer] <;> rfl

#print axioms stage_transfer
#print axioms guard_transfer

set_option maxHeartbeats 0 in
private theorem checked : ∀ b : Fin 10,Block b.val := by
  intro b
  unfold Block
  intro i j
  dsimp only
  have divEq : (291+41*b.val+i.val-291)/41=b.val := by omega
  have modEq : (291+41*b.val+i.val-291)%41=i.val := by omega
  have pEq : 2*(291+41*b.val+i.val)+j.val-2*(291+41*b.val+i.val)=j.val := by omega
  rw [guard_transfer]
  change Erdos556External.CoupledRecruitmentProfiles291.Admissible (291+41*b.val+i.val) (2*(291+41*b.val+i.val)+j.val) →
    Erdos556External.CoupledReturnProfiles291ShardBase.Guard (code (291+41*b.val+i.val) (2*(291+41*b.val+i.val)+j.val)) (291+41*b.val+i.val) (2*(291+41*b.val+i.val)+j.val)
  unfold code
  dsimp only
  rw [divEq,modEq,pEq]
  have hb : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=4 ∨ b.val=5 ∨ b.val=6 ∨ b.val=7 ∨ b.val=8 ∨ b.val=9 := by omega
  rcases hb with h|h|h|h|h|h|h|h|h|h
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard0.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard1.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard2.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard3.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard4.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard5.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard6.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard7.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard8.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledReturnProfiles291Shard9.checked i j
#print axioms checked

theorem valid {m p : Nat} (lower : 291≤m) (upper : m≤700)
    (admissible : Admissible m p) : Guard m p := by
  let b : Fin 10 := ⟨(m-291)/41,by omega⟩
  let i : Fin 41 := ⟨(m-291)%41,by omega⟩
  let j : Fin 85 := ⟨p-2*m,by obtain ⟨lo,hi,_⟩ := admissible;omega⟩
  have mEq : 291+41*b.val+i.val=m := by dsimp only [b,i];omega
  have pEq : 2*m+j.val=p := by have := admissible.1;dsimp only [j];omega
  have all := checked b i j
  dsimp only at all
  rw [mEq,pEq] at all
  exact all admissible

theorem g_upper {m p : Nat} (lower : 291≤m) (upper : m≤700)
    (admissible : Admissible m p) : g m p≤m := (valid lower upper admissible).1.1

theorem reserves {m p : Nat} (lower : 291≤m) (upper : m≤700)
    (admissible : Admissible m p) (side : Bool) :
    R0 m p≤sideOrder m p side ∧
    CoupledReserve291.Valid (g m p) (baseline m p side) (free m p side)
      (CoupledReserve291.ordinaryMarked m (rho m p) (R0 m p))
      (CoupledReserve291.pivotMarked m (rho m p) (R0 m p)) := (valid lower upper admissible).1.2 side

#print axioms valid
#print axioms g_upper
#print axioms reserves
end Erdos556External.CoupledReturnProfiles291
