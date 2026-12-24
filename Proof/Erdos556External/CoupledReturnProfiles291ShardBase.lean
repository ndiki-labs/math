module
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
namespace Erdos556External.CoupledReturnProfiles291ShardBase
open Erdos556 ReserveWindow798 BinomialCertificates
open SourceParityAttachments798 (cliqueCeiling)
open CoupledRecruitmentProfiles291 (g rho R0 Admissible)
set_option autoImplicit false
set_option maxRecDepth 65536

set_option maxHeartbeats 0

def free (c m p : Nat) (side : Bool) := if side then (c/4096)%4096 else c%4096
def halfPath (c m p : Nat) := c/(4096*4096)
def sideOrder (m p : Nat) (side : Bool) := if side then (8*m-p+1)/2 else 5*m-p
def baseline (m p : Nat) (side : Bool) := sideOrder m p side-R0 m p
def gap (m p : Nat) := 2*m+1-2*g m p
def pathOrder (m n D : Nat) := min (TailVariableWindows.q m n) (2*D)
def initial (c m p : Nat) (side : Bool) := pathOrder m (free c m p side) (gap m p)-gap m p
def order (m p : Nat) (b : Bool → Nat) (omissions : Nat) := min (g m p-omissions) (b false+b true+1)
def callGap (m p : Nat) (b : Bool → Nat) (omissions : Nat) := 2*m+1-2*order m p b omissions
def callInput (m p : Nat) (b : Bool → Nat) (omissions : Nat) (side : Bool) :=
  sideOrder m p side-(order m p b omissions-1-b (!side))
def callOrder (m p : Nat) (b : Bool → Nat) (omissions : Nat) (side : Bool) :=
  pathOrder m (callInput m p b omissions side) (callGap m p b omissions)
def derive (m p : Nat) (b : Bool → Nat) (omissions : Nat) (side : Bool) :=
  callOrder m p b omissions side-callGap m p b omissions
def stage (c m p : Nat) : Nat → (Bool → Nat) × (Bool → Nat)
  | 0 => let red:=derive m p (initial c m p) 2; (red,derive m p red 4)
  | i+1 =>
    let old:=stage c m p i
    let red:=fun side=>max (old.1 side) (derive m p old.2 2 side)
    (red,fun side=>max (old.2 side) (derive m p red 4 side))
def margin (c m p : Nat) (side : Bool) := min ((stage c m p 3).1 side) ((stage c m p 3).2 side)
def packets (c m p : Nat) (side : Bool) := (margin c m p side-3*halfPath c m p-8)/(halfPath c m p+1)
def commonPackets (c m p : Nat) := (packets c m p false+packets c m p true+1)/2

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

def ReserveGuard (c m p : Nat) : Prop :=
  g m p≤m ∧ ∀ side : Bool,R0 m p≤sideOrder m p side ∧
    CoupledReserve291.Valid (g m p) (baseline m p side) (free c m p side)
      (CoupledReserve291.ordinaryMarked m (rho m p) (R0 m p))
      (CoupledReserve291.pivotMarked m (rho m p) (R0 m p))
instance (c m p : Nat) : Decidable (ReserveGuard c m p) := inferInstanceAs (Decidable (_ ∧ _))

def InitialGuard (c m p : Nat) : Prop := ∀ side : Bool,
  26≤pathOrder m (free c m p side) (gap m p) ∧
  4*m+9≤5*pathOrder m (free c m p side) (gap m p) ∧
  pathOrder m (free c m p side) (gap m p)≤2*m+1 ∧
  max (2*pathOrder m (free c m p side) (gap m p)-1)
    (2*m+pathOrder m (free c m p side) (gap m p)/2)≤free c m p side ∧
  gap m p<pathOrder m (free c m p side) (gap m p) ∧
  pathOrder m (free c m p side) (gap m p)≤2*gap m p ∧ 4 ≤ initial c m p side
instance (c m p : Nat) : Decidable (InitialGuard c m p) := inferInstanceAs (Decidable (∀ side : Bool,_))

def WindowGuard (c m p : Nat) : Prop :=
  CallGuard m p (initial c m p) 2 ∧
  (∀ i : Fin 4,CallGuard m p (stage c m p i.val).1 4) ∧
  (∀ i : Fin 3,CallGuard m p (stage c m p i.val).2 2)
instance (c m p : Nat) : Decidable (WindowGuard c m p) := inferInstanceAs (Decidable (_ ∧ _))

def PacketGuard (c m p : Nat) : Prop :=
  (halfPath c m p=3 ∨ halfPath c m p=4) ∧
  (∀ side : Bool,g m p-5≤(stage c m p 3).1 side ∧ g m p-3≤(stage c m p 3).2 side ∧
    3*halfPath c m p+8≤margin c m p side) ∧
  m+1≤margin c m p false+margin c m p true ∧
  gap m p+13≤2*min (margin c m p false) (margin c m p true) ∧
  gap m p+11≤sideOrder m p false-(9*m+4)/5 ∧
  gap m p+11≤2*halfPath c m p*commonPackets c m p ∧
  (gap m p+10+2*halfPath c m p)/(2*halfPath c m p)+1≤g m p-6
instance (c m p : Nat) : Decidable (PacketGuard c m p) := inferInstanceAs (Decidable (_ ∧ _))

def Guard (c m p : Nat) : Prop := ReserveGuard c m p ∧ InitialGuard c m p ∧ WindowGuard c m p ∧ PacketGuard c m p
instance (c m p : Nat) : Decidable (Guard c m p) := inferInstanceAs (Decidable (_ ∧ _))

end Erdos556External.CoupledReturnProfiles291ShardBase
