module
import all Odd60RaisedRamp
import all Odd60HeadNumbers

/-! Transport the verified source certificate to the slightly raised
first degree. The old successful rows transport by monotonicity.
Only the seven previously exceptional rows are checked anew. -/
namespace Erdos556External.Odd60RaisedHeadNumbers

open Odd60RaisedRamp
set_option autoImplicit false
set_option maxRecDepth 8192

def degreeAfter (m s t : Nat) : Nat := minimumDegree m s-t

def missingCap (m s t a z : Nat) : Nat :=
  (ceiling m (z+t)+t*a+Nat.choose a 2)-(ceiling m s+1)

def credit (m t s : Nat) : Nat := Nat.choose t 2-(Nat.choose s 2-ceiling m s)

def Paid (m s t a z : Nat) : Prop :=
  ceiling m (a+t)+ceiling m (z+t)≤ceiling m s+max (credit m t (a+t)) (credit m t (z+t))

def Fits (m s t a z : Nat) : Prop :=
  let d := degreeAfter m s t
  let k := 2*m-a-2
  4≤a ∧ 3≤z ∧ 3≤d ∧ 2≤k ∧ k<z ∧
  ((9≤k ∧ k+3≤d ∧ z+max 20 (k+10)≤4*d) ∨ z+2≤2*d) ∧
  Odd67ClosurePaths.verify a d (missingCap m s t a z)=true ∧
  Odd67ClosurePaths.verify (a-1) (d-1) (missingCap m s t a z)=true

instance (m s t a z : Nat) : Decidable (Fits m s t a z) := by
  unfold Fits
  infer_instance

private theorem ceiling_mono (m s : Nat) : Odd60Ramp.ceiling m s≤ceiling m s :=
  Nat.le_add_right _ _

private theorem internal_degree_mono (m s t : Nat) :
    Odd60HeadNumbers.degreeAfter m s t≤degreeAfter m s t :=
  Nat.sub_le_sub_right (degree_mono m s) _

private theorem degree_weakens {n before after edges : Nat} (le : before≤after) :
    Odd67ClosurePaths.verify n before edges=true →
    Odd67ClosurePaths.verify n after edges=true := by
  intro earlier
  unfold Odd67ClosurePaths.verify at earlier ⊢
  apply List.all_eq_true.mpr
  intro i hi
  have member : i∈List.range (n-1-before+1-(n-1)/2) := by
    have h := List.mem_range.mp hi
    exact List.mem_range.mpr (by omega)
  exact List.all_eq_true.mp earlier i member

private theorem fits_mono {m s t a z : Nat} (small : z+t<4*m+1) (h : Odd60HeadNumbers.Fits m s t a z) :
    Fits m s t a z := by
  have degree := internal_degree_mono m s t
  have savings : missingCap m s t a z≤Odd60HeadNumbers.missingCap m s t a z := by
    unfold missingCap Odd60HeadNumbers.missingCap
    rw [before_raise m _ small]
    exact Nat.sub_le_sub_left (by have h := ceiling_mono m s;omega) _
  obtain ⟨aSize,zSize,dSize,kSize,room,route,spans,shorter⟩ := h
  have full : Odd67ClosurePaths.verify a (degreeAfter m s t) (missingCap m s t a z)=true :=
    degree_weakens degree (Odd67ClosurePaths.weaken savings spans)
  have reduced : Odd67ClosurePaths.verify (a-1) (degreeAfter m s t-1) (missingCap m s t a z)=true :=
    degree_weakens (Nat.sub_le_sub_right degree 1) (Odd67ClosurePaths.weaken savings shorter)
  refine ⟨aSize,zSize,dSize.trans degree,kSize,room,?_,full,reduced⟩
  rcases route with ⟨lo,stock,density⟩ | pan
  · exact Or.inl ⟨lo,stock.trans degree,density.trans (Nat.mul_le_mul_left _ degree)⟩
  exact Or.inr (pan.trans (Nat.mul_le_mul_left _ degree))

private theorem exceptional_fits {m s t a z : Nat} (h : Odd60HeadNumbers.Exceptional m s t a z) :
    Fits m s t a z := by
  rcases h with ⟨rfl,⟨rfl,patterns⟩|⟨rfl,rfl,patterns⟩⟩
  · rcases patterns with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> decide +kernel
  · rcases patterns with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

theorem covers {m s t a z : Nat} (lo : 60≤m) (hi : m≤61) (start : 4*m+1≤s)
    (top : s≤4*m+6) (few : t<32) (aLower : degreeAfter m s t+1≤a) (sorted : a≤z)
    (mass : a+z+t=s) : Paid m s t a z ∨ (2*m+1≤a+t ∧ 2*m+1≤z+t ∧ (t<30 → Fits m s t a z)) := by
  have old := internal_degree_mono m s t
  have oldFloor : m+8≤Odd60Ramp.minimumDegree m s := by
    have surplusFloor : 7≤Odd60Ramp.surplus m s := by
      unfold Odd60Ramp.surplus
      split_ifs <;> omega
    unfold Odd60Ramp.minimumDegree
    split_ifs <;> omega
  have floor := oldFloor.trans (degree_mono m s)
  have rightSmall : z+t<4*m+1 := by
    unfold degreeAfter at aLower
    omega
  have leftSmall : a+t<4*m+1 := by omega
  rcases Odd60HeadNumbers.covers lo hi start top few (by omega) sorted mass with paid | surviving
  · left
    unfold Paid credit
    rw [before_raise m _ leftSmall,before_raise m _ rightSmall]
    exact paid.trans (Nat.add_le_add_right (ceiling_mono m s) _)
  right
  refine ⟨surviving.1,surviving.2.1,?_⟩
  intro small
  exact (surviving.2.2 small).elim (fits_mono rightSmall) exceptional_fits

#print axioms covers
end Erdos556External.Odd60RaisedHeadNumbers
