module
import all C13GirthNineExterior

/-! Christian Hissibini, private. Numeric inequalities used after the
true bipartite cut has been recruited in the shortest-nine-cycle branch. -/
namespace Erdos556External.C13NineRimNumbers

open C13OddRimBudget C13GirthNineExterior
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def highDegree (n : Nat) : Nat := if n≤45 then 7 else if n=46 then 8 else 10
def joinDegree (n : Nat) : Nat := if n=48 then 11 else 10
def lowDebt (n : Nat) : Nat := n-29-(highDegree n-1)
def maxLow (n : Nat) : Nat :=
  if n=44 then 0 else if n=45 then 2 else if n=46 then 4 else if n=47 then 8 else 10

theorem pathRoom : ∀ n : Fin 49,44≤n.val →
    missingCap n.val < (highDegree n.val-1)*(highDegree n.val-1) ∧
    missingCap n.val < (highDegree n.val-1)*(n.val-29-(joinDegree n.val-1)) ∧
    missingCap n.val < (joinDegree n.val-2)*(joinDegree n.val-2) := by decide +kernel

theorem product (a b : Nat) : a*b≤(a+b)*(a+b)/4 := by
  have ordered (x y : Nat) (h : x≤y) : 4*(x*y)≤(x+y)*(x+y) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm k x]
    omega
  have square : 4*(a*b)≤(a+b)*(a+b) := by
    by_cases h : a≤b
    · exact ordered a b h
    simpa only [Nat.add_comm b a,Nat.mul_comm b a] using ordered b a (by omega)
  exact (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by rwa [Nat.mul_comm])

theorem stopLow : ∀ n : Fin 49,44≤n.val →
    missingCap n.val + (maxLow n.val+1)*(maxLow n.val+1)/4 <
      lowDebt n.val*(maxLow n.val+1) := by decide +kernel

private theorem crossBound : ∀ r s : Fin 21,
    2*(r.val+s.val)≤40+r.val*s.val ∧
    ((1≤r.val ∧ 1≤s.val)→2*(r.val+s.val)≤22+r.val*s.val) ∧
    ((2≤r.val ∧ 2≤s.val)→2*(r.val+s.val)≤4+r.val*s.val) := by decide +kernel

private theorem small45 : ∀ h : Fin 3,2*h.val+h.val*h.val/4≤10*h.val := by decide +kernel
private theorem small46 : ∀ h : Fin 5,1≤h.val → 40+2*h.val+h.val*h.val/4<35+10*h.val := by
  decide +kernel
private theorem large47 : ∀ h : Fin 9,4≤h.val → 40+2*h.val+h.val*h.val/4<19+9*h.val := by
  decide +kernel

theorem earlyBudget (n a b p q r s : Nat) (lo : 44≤n) (hi : n≤47)
    (sumSides : a+b=n-9) (aCap : a≤20) (bCap : b≤20)
    (rCap : r≤a) (sCap : s≤b)
    (few : p+q≤maxLow n) (left : 46≤n→a-15≤r+p) (right : 46≤n→b-15≤s+q) :
    9+a*b+2*(r+s+p+q)+p*q<manuscriptFloor n+lowDebt n*(p+q)+r*s := by
  let h := p+q
  have pq : p*q≤h*h/4 := product p q
  have ab := product a b
  rw [sumSides] at ab
  have C := crossBound ⟨r,by omega⟩ ⟨s,by omega⟩
  change 2*(r+s)≤40+r*s ∧
    ((1≤r ∧ 1≤s)→2*(r+s)≤22+r*s) ∧ ((2≤r ∧ 2≤s)→2*(r+s)≤4+r*s) at C
  have cases : n=44 ∨ n=45 ∨ n=46 ∨ n=47 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · change h≤0 at few
    change a*b≤306 at ab
    change 9+a*b+2*(r+s+p+q)+p*q<377+9*(p+q)+r*s
    have pZero : p=0 := by omega
    have none : p*q=0 := by simp [pZero]
    omega
  · change h≤2 at few
    change a*b≤324 at ab
    change 9+a*b+2*(r+s+p+q)+p*q<382+10*(p+q)+r*s
    have pay := small45 ⟨h,by omega⟩
    change 2*h+h*h/4≤10*h at pay
    omega
  · change h≤4 at few
    change a*b≤342 at ab
    change 9+a*b+2*(r+s+p+q)+p*q<386+10*(p+q)+r*s
    by_cases positive : 1≤h
    · have pay := small46 ⟨h,by omega⟩ positive
      change 40+2*h+h*h/4<35+10*h at pay
      omega
    have letR := left (by decide)
    have letS := right (by decide)
    have paid := C.2.2 ⟨by omega,by omega⟩
    have pZero : p=0 := by omega
    have none : p*q=0 := by simp [pZero]
    omega
  change h≤8 at few
  change a*b≤361 at ab
  change 9+a*b+2*(r+s+p+q)+p*q<389+9*(p+q)+r*s
  have letR := left (by decide)
  have letS := right (by decide)
  by_cases four : 4≤h
  · have pay := large47 ⟨h,by omega⟩ four
    change 40+2*h+h*h/4<19+9*h at pay
    omega
  by_cases small : h≤1
  · have paid := C.2.2 ⟨by omega,by omega⟩
    have cap := Nat.div_le_div_right (c:=4) (Nat.mul_le_mul small small)
    change h*h/4≤0 at cap
    omega
  by_cases both : 1≤r ∧ 1≤s
  · have paid := C.2.1 both
    have three : h≤3 := by omega
    have cap := Nat.div_le_div_right (c:=4) (Nat.mul_le_mul three three)
    change h*h/4≤2 at cap
    omega
  have h3 : h=3 := by omega
  have narrower : a*b=360 := by
    have shape : a=18 ∧ b=20 ∨ a=20 ∧ b=18 := by omega
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have noOverlap : p*q=0 := by
    have one : p=0 ∨ q=0 := by omega
    rcases one with rfl | rfl <;> simp
  omega

#print axioms earlyBudget

end Erdos556External.C13NineRimNumbers
