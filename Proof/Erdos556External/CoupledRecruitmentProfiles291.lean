module
import all Erdos556External.CoupledRecruitmentProfiles291ShardBase
import all Erdos556External.CoupledRecruitmentProfiles291Shard0
import all Erdos556External.CoupledRecruitmentProfiles291Shard1
import all Erdos556External.CoupledRecruitmentProfiles291Shard2
import all Erdos556External.CoupledRecruitmentProfiles291Shard3
import all Erdos556External.CoupledRecruitmentProfiles291Shard4
import all Erdos556External.CoupledRecruitmentProfiles291Shard5
import all Erdos556External.CoupledRecruitmentProfiles291Shard6
import all Erdos556External.CoupledRecruitmentProfiles291Shard7
import all Erdos556External.CoupledRecruitmentProfiles291Shard8
import all Erdos556External.CoupledRecruitmentProfiles291Shard9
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
namespace Erdos556External.CoupledRecruitmentProfiles291
open Erdos556 FiniteReserves BinomialCertificates ReserveWindow798
open SourceParityAttachments798 (cliqueCeiling)
open CoupledAdaptiveFrame291
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def blockCode : Nat → Nat → Nat → Nat
  | 0 => Erdos556External.CoupledRecruitmentProfiles291Shard0.codeBlock
  | 1 => Erdos556External.CoupledRecruitmentProfiles291Shard1.codeBlock
  | 2 => Erdos556External.CoupledRecruitmentProfiles291Shard2.codeBlock
  | 3 => Erdos556External.CoupledRecruitmentProfiles291Shard3.codeBlock
  | 4 => Erdos556External.CoupledRecruitmentProfiles291Shard4.codeBlock
  | 5 => Erdos556External.CoupledRecruitmentProfiles291Shard5.codeBlock
  | 6 => Erdos556External.CoupledRecruitmentProfiles291Shard6.codeBlock
  | 7 => Erdos556External.CoupledRecruitmentProfiles291Shard7.codeBlock
  | 8 => Erdos556External.CoupledRecruitmentProfiles291Shard8.codeBlock
  | 9 => Erdos556External.CoupledRecruitmentProfiles291Shard9.codeBlock
  | _ => fun _ _ => 0

def code (m p : Nat) : Nat :=
  let i := m-291
  blockCode (i/41) (i%41) (p-2*m)
def rho (m p : Nat) := code m p%1000
def stability (m p : Nat) := (code m p/1000)%32
def defects (m p : Nat) := (code m p/(1000*32))%256
def cover (m p : Nat) := (code m p/(1000*32*256))%128
def tangent (m p : Nat) := (code m p/(1000*32*256*128))%16
def g (m p : Nat) := CoupledJProfiles291.witnesses m p
def L (m p : Nat) := 5*m-p
def cutSum (m p : Nat) := 8*m-p
def cross (m p : Nat) := stability m p*(stability m p+3)+1
def pruning (m p : Nat) := (6*m+2)/(defects m p+1)
def retained (m p : Nat) := m-5-pruning m p
def gap (m p : Nat) := 2*m+1-2*retained m p
def coverTangent (m p : Nat) := (cover m p+1)/2
def R0 (m p : Nat) := 2*cover m p+6

def Admissible (m p : Nat) : Prop :=
  2*m+1≤p ∧ p≤2*m+84 ∧ 32*(m*m)<9*((4*m+1-p)*(4*m+1-p))
instance (m p : Nat) : Decidable (Admissible m p) := inferInstanceAs (Decidable (_ ∧ _))

def BandGuard (m p : Nat) : Prop :=
  stability m p+1≤85 ∧ tangent m p≤42 ∧ tangent m p+1≤stability m p+1 ∧
  1000*chooseCount (stability m p+1) 2*m+rho m p*tangent m p*(stability m p+1)*m<
    500*tangent m p*(stability m p+1-tangent m p-1)*cutSum m p ∧
  6*rho m p*m+6000*cross m p<1000*cutSum m p ∧
  6*rho m p*m+4000*cross m p+2000*(m+7)<1000*cutSum m p ∧
  cross m p≤m ∧ TriangleFreeBound.triangleBound (stability m p)≤cross m p-1
instance (m p : Nat) : Decidable (BandGuard m p) := inferInstanceAs (Decidable (_ ∧ _))

def AbsorptionGuard (m p : Nat) : Prop :=
  6*m+2<(pruning m p+1)*(defects m p+1) ∧ 3≤retained m p ∧
  gap m p+1≤retained m p/2 ∧
  cliqueCeiling m+4*(gap m p-1)+max 3 (gap m p-1)+44≤L m p ∧
  rho m p*m+1000*(cross m p+defects m p+44+(2*m+1-retained m p+2*defects m p))≤500*cutSum m p
instance (m p : Nat) : Decidable (AbsorptionGuard m p) := inferInstanceAs (Decidable (_ ∧ _))

def SeparationGuard (m p : Nat) : Prop :=
  2000*(2*m+60)+2*rho m p*m+6000<1000*cutSum m p ∧
  cliqueCeiling m+118≤L m p ∧ m+cliqueCeiling m+2≤L m p ∧ 1≤cross m p
instance (m p : Nat) : Decidable (SeparationGuard m p) := inferInstanceAs (Decidable (_ ∧ _))

def OrderGuard (m p : Nat) : Prop :=
  1≤cover m p ∧ cover m p+1≤85 ∧ coverTangent m p≤42 ∧ coverTangent m p+1≤cover m p+1 ∧
  1000*chooseCount (cover m p+1) 2*(2*m-g m p)<
    500*coverTangent m p*(cover m p+1-coverTangent m p-1)*cutSum m p ∧
  cover m p+6≤g m p ∧ m+4+(cover m p+6)≤2*g m p-1 ∧ R0 m p≤rho m p*m/1000+1
instance (m p : Nat) : Decidable (OrderGuard m p) := inferInstanceAs (Decidable (_ ∧ _))

def Guard (m p : Nat) : Prop :=
  CoupledClique291.Valid m (L m p) (g m p) ∧ BandGuard m p ∧
    AbsorptionGuard m p ∧ SeparationGuard m p ∧ OrderGuard m p
instance (m p : Nat) : Decidable (Guard m p) := inferInstanceAs (Decidable (_ ∧ _))

private def Block (b : Nat) : Prop := ∀ i : Fin 41,∀ j : Fin 85,
  let m:=291+41*b+i.val
  let p:=2*m+j.val
  Admissible m p → Guard m p

set_option maxHeartbeats 0 in
private theorem checked : ∀ b : Fin 10,Block b.val := by
  intro b
  unfold Block
  intro i j
  dsimp only
  have divEq : (291+41*b.val+i.val-291)/41=b.val := by omega
  have modEq : (291+41*b.val+i.val-291)%41=i.val := by omega
  have pEq : 2*(291+41*b.val+i.val)+j.val-2*(291+41*b.val+i.val)=j.val := by omega
  change Erdos556External.CoupledRecruitmentProfiles291ShardBase.Admissible (291+41*b.val+i.val) (2*(291+41*b.val+i.val)+j.val) →
    Erdos556External.CoupledRecruitmentProfiles291ShardBase.Guard (code (291+41*b.val+i.val) (2*(291+41*b.val+i.val)+j.val)) (291+41*b.val+i.val) (2*(291+41*b.val+i.val)+j.val)
  unfold code
  dsimp only
  rw [divEq,modEq,pEq]
  have hb : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=4 ∨ b.val=5 ∨ b.val=6 ∨ b.val=7 ∨ b.val=8 ∨ b.val=9 := by omega
  rcases hb with h|h|h|h|h|h|h|h|h|h
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard0.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard1.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard2.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard3.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard4.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard5.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard6.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard7.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard8.checked i j
  · rw [h]
    simp only [blockCode]
    exact Erdos556External.CoupledRecruitmentProfiles291Shard9.checked i j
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

theorem actual_admissible {m : Nat} (lower : 291≤m) (upper : m≤700)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour) :
    Admissible m (outer F).length := by
  have old := ActualAdaptiveJ291.actual_exterior_admissible lower upper F
  exact ⟨CoupledRealOrders291.actual_exterior_strict F,old.2.1,by simpa only [Nat.mul_assoc] using old.2.2⟩

structure Contracts (m p n : Nat) : Prop where
  clique : CoupledClique291.Valid m (L m p) (g m p)
  lowCaps : CoupledLowCaps291.Valid m (rho m p) (stability m p) (tangent m p)
    (cross m p) (defects m p) (pruning m p) (L m p) n
  coverPositive : 1≤cover m p
  coverBound : cover m p+1≤85
  coverTangentBound : coverTangent m p≤42
  coverRoom : coverTangent m p+1≤cover m p+1
  coverMargin : 1000*chooseCount (cover m p+1) 2*(2*m-g m p)<
    500*coverTangent m p*(cover m p+1-coverTangent m p-1)*n
  pivotRoom : cover m p+6≤g m p
  recruitRoom : m+4+(cover m p+6)≤2*g m p-1
  oldRoom : R0 m p≤rho m p*m/1000+1

theorem contracts {m p n : Nat} (lower : 291≤m) (upper : m≤700)
    (admissible : Admissible m p) (fullRealSum : cutSum m p≤n) : Contracts m p n := by
  obtain ⟨clique,hb,ha,hs,ho⟩ := valid lower upper admissible
  obtain ⟨bBound,tBound,room,pairMargin,threeMargin,internalMargin,qSmall,weakBudget⟩ := hb
  obtain ⟨pruningMargin,retainedLower,connectors,sideCapacity,classCapacity⟩ := ha
  obtain ⟨rareMargin,singletonSide,paritySide,qPositive⟩ := hs
  obtain ⟨coverPositive,coverBound,coverTangentBound,coverRoom,coverMargin,pivotRoom,recruitRoom,oldRoom⟩ := ho
  have n1000 := Nat.mul_le_mul_left 1000 fullRealSum
  have n500 := Nat.mul_le_mul_left 500 fullRealSum
  have nPair := Nat.mul_le_mul_left
    (500*tangent m p*(stability m p+1-tangent m p-1)) fullRealSum
  have nCover := Nat.mul_le_mul_left
    (500*coverTangent m p*(cover m p+1-coverTangent m p-1)) fullRealSum
  exact {
    clique := clique
    lowCaps := {
      band := {
        large := by omega
        bBound := bBound
        tBound := tBound
        room := room
        pairMargin := lt_of_lt_of_le pairMargin nPair
        threeMargin := lt_of_lt_of_le threeMargin n1000
        internalMargin := lt_of_lt_of_le internalMargin n1000
        qSmall := qSmall
        weakBudget := weakBudget }
      absorption := {
        large := by omega
        pruning := pruningMargin
        retained := retainedLower
        connectors := connectors
        side := sideCapacity
        capacity := le_trans classCapacity n500 }
      separation := {
        large := by omega
        margin := lt_of_lt_of_le rareMargin n1000
        side := singletonSide }
      sideParity := paritySide
      qPositive := qPositive }
    coverPositive := coverPositive
    coverBound := coverBound
    coverTangentBound := coverTangentBound
    coverRoom := coverRoom
    coverMargin := lt_of_lt_of_le coverMargin nCover
    pivotRoom := pivotRoom
    recruitRoom := recruitRoom
    oldRoom := oldRoom }

#print axioms valid
#print axioms actual_admissible
#print axioms contracts
end Erdos556External.CoupledRecruitmentProfiles291
