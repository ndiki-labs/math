module
import all C13SmallCliqueBudget

/-! Christian Hissibini, private. Evaluate the ledger only on the
physical order, return length, and sizes of the two real shores. -/
namespace Erdos556External.C13SmallCliqueProfileNumbers

open C13SmallCliqueBudget (score scoreWith exteriorCap markedFee lightFee)
open C13SmallCliquePhysicalCut (degree)
open C13SmallCliqueMarkedBlocks (clique threshold)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem min_step (a b c v : Nat) (cap : b ≤ c+v) : min a b ≤ min a c+v := by omega

theorem debit (a : Fin 3) (q : Fin 12) (h l c v : Nat) (hFit : degree a*c ≤ h) (lFit : v ≤ l) :
    score a q h l c v+4*v ≤ score a q h l 0 0 := by
  have eBound : exteriorCap a h l c v ≤ exteriorCap a h l 0 0+v := by
    unfold exteriorCap
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    apply min_step
    have core : (degree a-1)*(h+l)+v-(degree a-1)*(degree a*c) ≤ (degree a-1)*(h+l)+v := Nat.sub_le _ _
    have paid := min_step (h*l) _ _ v core
    omega
  have hBound : markedFee a h c ≤ markedFee a h 0 := by
    let debit := (if a=1 then 2 else 0)
    have extra : clique a-1+debit ≤ clique a+3 := by
      have hi : debit ≤ 2 := by unfold debit;split <;> decide
      omega
    have product := Nat.mul_le_mul_right (degree a*c) extra
    change (clique a+3)*(h-degree a*c)+(clique a-1+debit)*(degree a*c) ≤ 
      (clique a+3)*(h-degree a*0)+(clique a-1+debit)*(degree a*0)
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
    have fit : h-degree a*c+degree a*c=h := by omega
    exact (Nat.add_le_add_left product _).trans (by rw [←Nat.mul_add,fit])
  have lBound : lightFee a l v+5*v ≤ lightFee a l 0 := by
    let charge := (if a=1 then 1 else 0)
    have hi : charge ≤ 1 := by unfold charge;split <;> decide
    have fit : l-v+v=l := by omega
    have product := Nat.mul_le_mul_right v hi
    change 6*(l-v)+charge*v+5*v ≤ 6*(l-0)+charge*0
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
    have rhs : 6*(l-v)+6*v=6*l := by rw [←Nat.mul_add,fit]
    omega
  simp only [score,scoreWith]
  omega

theorem actual_debit (a : Fin 3) (q : Fin 12) (h l c v e : Nat)
    (hFit : degree a*c≤h) (lFit : v≤l) :
    scoreWith a q h l c v e ≤ scoreWith a q h l 0 0 e := by
  have light : lightFee a l v≤lightFee a l 0 := by
    unfold lightFee
    have step : (if a=1 then 1 else 0)≤6 := by split <;> decide
    have pay := Nat.mul_le_mul_right v step
    have sum : 6*(l-v)+6*v=6*l := by rw [←Nat.mul_add,show l-v+v=l by omega]
    omega
  have mark : markedFee a h c≤markedFee a h 0 := by
    have step : clique a-1+(if a=1 then 2 else 0)≤clique a+3 := by split <;> omega
    have pay := Nat.mul_le_mul_right (degree a*c) step
    have sum : (clique a+3)*(h-degree a*c)+(clique a+3)*(degree a*c)=(clique a+3)*h := by
      rw [←Nat.mul_add,show h-degree a*c+degree a*c=h by omega]
    unfold markedFee
    simp only [Nat.mul_zero,Nat.sub_zero,Nat.add_zero]
    omega
  simp only [scoreWith]
  omega

def ceiling (a : Fin 3) (n : Nat) : Nat :=
  let j := n-38
  ((#[#[10,10,11,11,12,13,13,14,15,16,17,18],
      #[10,11,11,12,12,13,14,14,15,16,18,19],
      #[10,11,12,12,13,14,15,16,17,18,19,20]] : Array (Array Nat))[a.val]?.getD #[])[j]?.getD 22

private def chordCaps (a : Fin 3) (q : Fin 12) : Nat :=
  ((#[#[16,15,14,15,14,12,12,12,12,12,12,12],
      #[12,11,11,11,10,10,10,10,10,10,10,10],
      #[9,9,9,9,9,9,9,9,9,9,9,9]] : Array (Array Nat))[a.val]?.getD #[])[q.val]?.getD 0

private theorem chordExact : ∀ a : Fin 3,∀ q : Fin 12,
    C13SmallCliqueTightChords.cap a q=chordCaps a q := by decide +kernel

private def plain (a : Fin 3) (q : Fin 12) (h l : Nat) : Nat :=
  let p := q.val+11
  (RamseyC9.edgePairs (clique a)).length+p+chordCaps a q+
    C13SmallCliqueShortContactCap.cap a p+
    min (C13SmallCliqueExteriorCaps.cap (h+l))
      (min (C13SmallCliqueExteriorCaps.cap h) ((threshold a-1)*h/2)+C13SmallCliqueExteriorCaps.cap l+
        min (h*l) ((degree a-1)*(h+l)))+
      (clique a+3)*h+6*l

private theorem exactScore (a : Fin 3) (q : Fin 12) (h l : Nat) :
    score a q h l 0 0=plain a q h l := by
  simp only [score,scoreWith,plain,chordExact,exteriorCap,markedFee,lightFee,Nat.mul_zero,Nat.sub_zero,Nat.add_zero]

private def check (a : Fin 3) (n : Nat) : Prop :=
  ∀ q : Fin 12,ceiling a n < q.val+11→clique a+(q.val+11)+1 ≤ n→
    ∀ h : Fin 35,h.val ≤ n-clique a-(q.val+11)-1→
      plain a q h.val (n-clique a-(q.val+11)-1-h.val)<C13OddRimBudget.manuscriptFloor n

private instance (a : Fin 3) (n : Nat) : Decidable (check a n) := by unfold check;infer_instance

private theorem left : ∀ n : Fin 12,check 0 (38+n.val) := by decide +kernel
private theorem middle : ∀ n : Fin 12,check 1 (38+n.val) := by decide +kernel
private theorem right : ∀ n : Fin 12,check 2 (38+n.val) := by decide +kernel

theorem bound (a : Fin 3) (q : Fin 12) (n h l c v : Nat) (lo : 38 ≤ n) (hi : n ≤ 49)
    (fit : clique a+(q.val+11)+1+h+l=n) (hFit : degree a*c ≤ h) (lFit : v ≤ l)
    (dense : C13OddRimBudget.manuscriptFloor n ≤ score a q h l c v) : q.val+11 ≤ ceiling a n := by
  by_contra! excessive
  let t : Fin 12 := ⟨n-38,by omega⟩
  have tEq : 38+t.val=n := by change 38+(n-38)=n;omega
  have types : ∀ a : Fin 3,check a (38+t.val) := by
    intro a
    fin_cases a
    · exact left t
    · exact middle t
    exact right t
  have line := types a
  rw [tEq] at line
  have tiny : 3 ≤ clique a := by unfold clique;omega
  have test := line q excessive (by omega) ⟨h,by omega⟩ (by change h ≤ n-clique a-(q.val+11)-1;omega)
  change plain a q h (n-clique a-(q.val+11)-1-h)<C13OddRimBudget.manuscriptFloor n at test
  rw [show n-clique a-(q.val+11)-1-h=l by omega,←exactScore] at test
  have tax := debit a q h l c v hFit lFit
  omega

#print axioms bound
end Erdos556External.C13SmallCliqueProfileNumbers
