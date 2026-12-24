module
import all Erdos556External.CoupledJProfiles291ShardBase
import all Erdos556External.CoupledJProfiles291Shard0
import all Erdos556External.CoupledJProfiles291Shard1
import all Erdos556External.CoupledJProfiles291Shard2
import all Erdos556External.CoupledJProfiles291Shard3
import all Erdos556External.CoupledJProfiles291Shard4
import all Erdos556External.CoupledJProfiles291Shard5
import all Erdos556External.CoupledJProfiles291Shard6
import all Erdos556External.CoupledJProfiles291Shard7
import all Erdos556External.CoupledJProfiles291Shard8
import all Erdos556External.CoupledJProfiles291Shard9
import all Erdos556External.CoupledAdaptiveFrame291
import all Erdos556External.PeelingBudgetIdentity

/-! Private R68 candidate, Christian Hissibini. All admissible m,p
are covered, not just the successful rows printed by a script. The same
g is used for all diagonal side profiles, before the cleaning is known.
Small exact Nat guards are checked by decide, no native_decide. The
accepted recursive deletion budget is identified by budget_formula.
These numerical supports alone prove neither a graph nor Ramsey583.
-/
namespace Erdos556External.CoupledJProfiles291
open CoupledAdaptiveFrame291
set_option autoImplicit false
set_option maxRecDepth 65536

private def blockWitness : Nat → Nat → Nat → Nat
  | 0 => Erdos556External.CoupledJProfiles291Shard0.witnessesBlock
  | 1 => Erdos556External.CoupledJProfiles291Shard1.witnessesBlock
  | 2 => Erdos556External.CoupledJProfiles291Shard2.witnessesBlock
  | 3 => Erdos556External.CoupledJProfiles291Shard3.witnessesBlock
  | 4 => Erdos556External.CoupledJProfiles291Shard4.witnessesBlock
  | 5 => Erdos556External.CoupledJProfiles291Shard5.witnessesBlock
  | 6 => Erdos556External.CoupledJProfiles291Shard6.witnessesBlock
  | 7 => Erdos556External.CoupledJProfiles291Shard7.witnessesBlock
  | 8 => Erdos556External.CoupledJProfiles291Shard8.witnessesBlock
  | 9 => Erdos556External.CoupledJProfiles291Shard9.witnessesBlock
  | _ => fun _ _ => 0

#check blockWitness

def witnesses (m p : Nat) : Nat :=
  let i := m-291
  blockWitness (i/41) (i%41) (p-2*m)

def Admissible (m p : Nat) : Prop :=
  2*m≤p ∧ p≤2*m+84 ∧ 32*m*m<9*((4*m+1-p)*(4*m+1-p))
instance (m p : Nat) : Decidable (Admissible m p) := inferInstanceAs (Decidable (_ ∧ _))

def Valid (m p g : Nat) : Prop :=
  2*g-3≤p-1 ∧ 2*g-3+2≤p+(3*m+1) ∧ p+2<2*((2*g-3)+1) ∧
  (8*m+1-p)^2/4+2*p+(3*m+1)-2+
    ((2*g-3)*(p-1)-((2*g-3)*((2*g-3)+1))/2)<CoreBudgetTail.dominantFloor m
instance (m p g : Nat) : Decidable (Valid m p g) := inferInstanceAs (Decidable (_ ∧ _))

#check Valid

private def Block (b : Nat) : Prop := ∀ i : Fin 41,∀ j : Fin 85,
  let m := 291+41*b+i.val
  let p := 2*m+j.val
  Admissible m p → Valid m p (witnesses m p)
#check Block

set_option maxHeartbeats 0 in
private theorem checked : ∀ b : Fin 10,Block b.val := by
  intro b
  unfold Block
  intro i j
  dsimp only
  have divEq : (291+41*b.val+i.val-291)/41=b.val := by omega
  have modEq : (291+41*b.val+i.val-291)%41=i.val := by omega
  have pEq : 2*(291+41*b.val+i.val)+j.val-2*(291+41*b.val+i.val)=j.val := by omega
  unfold witnesses
  dsimp only
  rw [divEq,modEq,pEq]
  have hb : b.val=0 ∨ b.val=1 ∨ b.val=2 ∨ b.val=3 ∨ b.val=4 ∨ b.val=5 ∨ b.val=6 ∨ b.val=7 ∨ b.val=8 ∨ b.val=9 := by omega
  rcases hb with h|h|h|h|h|h|h|h|h|h
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard0.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard1.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard2.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard3.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard4.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard5.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard6.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard7.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard8.checked i j
  · rw [h]
    simp only [blockWitness]
    exact Erdos556External.CoupledJProfiles291Shard9.checked i j
#print axioms checked

theorem valid {m p : Nat} (lower : 291≤m) (upper : m≤700)
    (admissible : Admissible m p) : Valid m p (witnesses m p) := by
  let b : Fin 10 := ⟨(m-291)/41,by omega⟩
  let i : Fin 41 := ⟨(m-291)%41,by omega⟩
  let j : Fin 85 := ⟨p-2*m,by obtain ⟨lo,hi,_⟩ := admissible;omega⟩
  have mEq : 291+41*b.val+i.val=m := by dsimp only [b,i];omega
  have pEq : 2*m+j.val=p := by have := admissible.1;dsimp only [j];omega
  have all := checked b i j
  dsimp only at all
  rw [mEq,pEq] at all
  exact all admissible

def profile {m p : Nat} (lower : 291≤m) (upper : m≤700)
    (admissible : Admissible m p) : NumericProfile m p := by
  have facts := valid lower upper admissible
  refine ⟨witnesses m p,facts.2.1,facts.2.2.1,?_⟩
  rw [PeelingBudgetIdentity.budget_formula _ _ facts.1]
  exact facts.2.2.2

#check valid
#print axioms valid
#check profile
#print axioms profile
end Erdos556External.CoupledJProfiles291
