module
import all C8ConnectedReduction

/-! Christian Hissibini, private. Numerical cutoffs for the two separate
incidence counts used on a large bipartite core. -/
namespace Erdos556External.C8BipartiteNumbers
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def target (l b : Nat) : Nat := 4*(l+b)+20

def feasible (l b : Nat) : Prop := 21≤l+b ∧ l+b≤29 ∧ target l b≤l*b

instance (l b : Nat) : Decidable (feasible l b) := by unfold feasible; infer_instance

def slope (l b : Nat) : Nat := Nat.choose (target l b/b) 2

def wantsTriple (l b : Nat) : Prop :=
  3*Nat.choose l 3+b*(target l b/b)*slope l b <
    b*Nat.choose (target l b/b) 3+target l b*slope l b

instance (l b : Nat) : Decidable (wantsTriple l b) := by unfold wantsTriple; infer_instance

theorem wants_some_triple {l b : Nat} (possible : feasible l b) :
    wantsTriple l b ∨ wantsTriple b l := by
  have checked : ∀ l b : Fin 30, feasible l.val b.val → wantsTriple l.val b.val ∨ wantsTriple b.val l.val :=
    by decide +kernel
  have room := possible.2.1
  exact checked ⟨l,by omega⟩ ⟨b,by omega⟩ possible

theorem tangent {k d : Nat} (kRoom : k≤29) (dRoom : d≤29) :
    Nat.choose k 3+d*Nat.choose k 2 ≤ Nat.choose d 3+k*Nat.choose k 2 := by
  have checked : ∀ k d : Fin 30,
      Nat.choose k.val 3+d.val*Nat.choose k.val 2 ≤ Nat.choose d.val 3+k.val*Nat.choose k.val 2 :=
    by decide +kernel
  exact checked ⟨k,by omega⟩ ⟨d,by omega⟩

private theorem block_le {l b a s : Nat} (wide : 6≤b) (small : s≤a) (bound : a≤l) :
    3*a+(b-3)*(l-a) ≤ 3*s+(b-3)*(l-s) := by
  have charged := Nat.mul_le_mul_right (a-s) (show 3≤b-3 by omega)
  have first : l-s=(l-a)+(a-s) := by omega
  rw [first,Nat.mul_add]
  omega

private theorem checked_shape {l b : Nat} (possible : feasible l b) (width : 11≤b) :
    8+(b-3)*(l-4)<target l b ∧ 17+(b-3)*(l-5)<target l b ∧
      (target l b≤15+(b-3)*(l-4) → l=15 ∧ b=14) := by
  have checked : ∀ l b : Fin 30, feasible l.val b.val → 11≤b.val →
      8+(b.val-3)*(l.val-4)<target l.val b.val ∧ 17+(b.val-3)*(l.val-5)<target l.val b.val ∧
      (target l.val b.val≤15+(b.val-3)*(l.val-4) → l.val=15 ∧ b.val=14) :=
    by decide +kernel
  have room := possible.2.1
  exact checked ⟨l,by omega⟩ ⟨b,by omega⟩ possible width

theorem surviving_shape {l b a c d : Nat} (possible : feasible l b) (aMin : 4≤a)
    (aMax : a≤l) (dMin : 2*a≤d) (dMax : d≤b-3) (rightDegree : 15≤3*a+2*c)
    (paid : target l b+d*c≤3*a+2*c+d+(b-3)*(l-a)) :
    l=15 ∧ b=14 ∧ a=5 ∧ c=0 ∧ d=11 := by
  have width : 11≤b := by omega
  obtain ⟨caseFour,caseMore,caseZero⟩ := checked_shape possible width
  by_cases positive : c=0
  · have five : 5≤a := by omega
    have cut := block_le (l:=l) (b:=b) (a:=a) (s:=5) (by omega) five aMax
    have ceiling : target l b≤15+(b-3)*(l-4) := by
      have key : l-4=(l-5)+1 := by omega
      rw [key,Nat.mul_add,Nat.mul_one]
      rw [positive,Nat.mul_zero] at paid
      omega
    obtain ⟨rfl,rfl⟩ := caseZero ceiling
    have exactlyFive : a=5 := by
      by_contra extra
      have cap := block_le (l:=15) (b:=14) (a:=a) (s:=6) (by decide) (by omega) aMax
      rw [positive,Nat.mul_zero] at paid
      change 136+0≤3*a+2*0+d+11*(15-a) at paid
      omega
    subst a
    subst c
    exact ⟨rfl,rfl,rfl,rfl,by change 136+d*0≤15+0+d+110 at paid;omega⟩
  have expanded : d*c+2=(d-2)*(c-1)+2*c+d := by
    have left : d=d-2+2 := by omega
    have right : c=c-1+1 := by omega
    calc
      d*c+2 = (d-2+2)*(c-1+1)+2 := congrArg₂ (fun x y => x*y+2) left right
      _ = (d-2)*(c-1)+2*(c-1+1)+(d-2+2) := by ring
      _ = (d-2)*(c-1)+2*c+d := by rw [←left,←right]
  by_cases four : a=4
  · have two : 2≤c := by omega
    have product := Nat.mul_le_mul (show 6≤d-2 by omega) (show 1≤c-1 by omega)
    rw [four] at paid
    omega
  have cut := block_le (s:=5) (b:=b) (by omega) (by omega : 5≤a) aMax
  omega

#print axioms wants_some_triple
#print axioms surviving_shape
end Erdos556External.C8BipartiteNumbers
