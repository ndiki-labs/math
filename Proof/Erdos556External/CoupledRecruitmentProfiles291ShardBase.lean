module
import all Erdos556External.CoupledLowCaps291
import all Erdos556External.CoupledClique291
import all Erdos556External.CoupledRealOrders291

/-! Private R70 necessary exact numeric contracts, Christian Hissibini.
Contract fixed BEFORE sources in R70-RECRUITMENT-CERTIFICATE-CONTRACT.md.
Untrusted candidate codes are accepted only by ordinary kernel decide
on ALL actual m,p indices. The SAME qualified R68 g is used. Full real
N>=8m-p is retained, independent of the two coarse numerical side bounds.
No graph/colouring enumeration, no external theorem/script premise.
Selected consumer actual coupled return factory -> CoupledOddBand291.
This module alone is not a Ramsey branch or an admission unit.
-/
namespace Erdos556External.CoupledRecruitmentProfiles291ShardBase
open Erdos556 FiniteReserves BinomialCertificates ReserveWindow798
open SourceParityAttachments798 (cliqueCeiling)
open CoupledAdaptiveFrame291
set_option autoImplicit false
set_option maxRecDepth 65536

def rho (c m p : Nat) := c%1000
def stability (c m p : Nat) := (c/1000)%32
def defects (c m p : Nat) := (c/(1000*32))%256
def cover (c m p : Nat) := (c/(1000*32*256))%128
def tangent (c m p : Nat) := (c/(1000*32*256*128))%16
def g (m p : Nat) := CoupledJProfiles291.witnesses m p
def L (m p : Nat) := 5*m-p
def cutSum (m p : Nat) := 8*m-p
def cross (c m p : Nat) := stability c m p*(stability c m p+3)+1
def pruning (c m p : Nat) := (6*m+2)/(defects c m p+1)
def retained (c m p : Nat) := m-5-pruning c m p
def gap (c m p : Nat) := 2*m+1-2*retained c m p
def coverTangent (c m p : Nat) := (cover c m p+1)/2
def R0 (c m p : Nat) := 2*cover c m p+6

def Admissible (m p : Nat) : Prop :=
  2*m+1≤p ∧ p≤2*m+84 ∧ 32*(m*m)<9*((4*m+1-p)*(4*m+1-p))
instance (m p : Nat) : Decidable (Admissible m p) := inferInstanceAs (Decidable (_ ∧ _))

def BandGuard (c m p : Nat) : Prop :=
  stability c m p+1≤85 ∧ tangent c m p≤42 ∧ tangent c m p+1≤stability c m p+1 ∧
  1000*chooseCount (stability c m p+1) 2*m+rho c m p*tangent c m p*(stability c m p+1)*m<
    500*tangent c m p*(stability c m p+1-tangent c m p-1)*cutSum m p ∧
  6*rho c m p*m+6000*cross c m p<1000*cutSum m p ∧
  6*rho c m p*m+4000*cross c m p+2000*(m+7)<1000*cutSum m p ∧
  cross c m p≤m ∧ TriangleFreeBound.triangleBound (stability c m p)≤cross c m p-1
instance (c m p : Nat) : Decidable (BandGuard c m p) := inferInstanceAs (Decidable (_ ∧ _))

def AbsorptionGuard (c m p : Nat) : Prop :=
  6*m+2<(pruning c m p+1)*(defects c m p+1) ∧ 3≤retained c m p ∧
  gap c m p+1≤retained c m p/2 ∧
  cliqueCeiling m+4*(gap c m p-1)+max 3 (gap c m p-1)+44≤L m p ∧
  rho c m p*m+1000*(cross c m p+defects c m p+44+(2*m+1-retained c m p+2*defects c m p))≤500*cutSum m p
instance (c m p : Nat) : Decidable (AbsorptionGuard c m p) := inferInstanceAs (Decidable (_ ∧ _))

def SeparationGuard (c m p : Nat) : Prop :=
  2000*(2*m+60)+2*rho c m p*m+6000<1000*cutSum m p ∧
  cliqueCeiling m+118≤L m p ∧ m+cliqueCeiling m+2≤L m p ∧ 1≤cross c m p
instance (c m p : Nat) : Decidable (SeparationGuard c m p) := inferInstanceAs (Decidable (_ ∧ _))

def OrderGuard (c m p : Nat) : Prop :=
  1≤cover c m p ∧ cover c m p+1≤85 ∧ coverTangent c m p≤42 ∧ coverTangent c m p+1≤cover c m p+1 ∧
  1000*chooseCount (cover c m p+1) 2*(2*m-g m p)<
    500*coverTangent c m p*(cover c m p+1-coverTangent c m p-1)*cutSum m p ∧
  cover c m p+6≤g m p ∧ m+4+(cover c m p+6)≤2*g m p-1 ∧ R0 c m p≤rho c m p*m/1000+1
instance (c m p : Nat) : Decidable (OrderGuard c m p) := inferInstanceAs (Decidable (_ ∧ _))

def Guard (c m p : Nat) : Prop :=
  CoupledClique291.Valid m (L m p) (g m p) ∧ BandGuard c m p ∧
    AbsorptionGuard c m p ∧ SeparationGuard c m p ∧ OrderGuard c m p
instance (c m p : Nat) : Decidable (Guard c m p) := inferInstanceAs (Decidable (_ ∧ _))

end Erdos556External.CoupledRecruitmentProfiles291ShardBase
