module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. The numerical contract for the
finite even cut recurrence. A certificate supplies just the hereditary
cap on orders and the inequalities used in the graph proof. -/
namespace Erdos556External.Even47Numerics

set_option autoImplicit false

def order (k : Nat) : Nat := 8*k-3
def base (k : Nat) : Nat := 4*k-2
def quarterCeil (s : Nat) : Nat := (s+3)/4
def pairs (s : Nat) : Nat := s*(s-1)/2

def smallCap (k s : Nat) : Nat :=
  if s<base k then
    let block := 2*k-2
    if s-1≤block then pairs (s-1+1) else pairs (block+1)+pairs (s-1-block+1)
  else s*s/4

def triangleNumerator (c s : Nat) : Nat :=
  (8*c+3)^2*pairs s+27*c*(2*c+1)^2*s

def triangleDenominator (c : Nat) : Nat :=
  216*c^2+48*c+(8*c+3)^2

def triangleCap (k s : Nat) : Nat :=
  triangleNumerator (k-2) s/triangleDenominator (k-2)

structure Profile (k : Nat) where
  cap : Nat → Nat
  small : ∀ s,s≤base k → smallCap k s≤cap s
  increasing : ∀ s t,s≤t → t≤order k → cap s≤cap t
  step : ∀ s,base k<s → s≤order k → cap (s-1)+quarterCeil s+5≤cap s
  triangle : ∀ s,base k<s → s≤order k → triangleCap k s≤cap s
  cut : ∀ s i,base k<s → s≤order k → max 26 (quarterCeil s+7)≤i →
    i≤(s+25)/2 → cap i+cap (s+25-i)≤cap s
  terminal : 3*cap (order k)<pairs (order k)

/-- Account for every true cut of size at most 25 using just the
size-25 numerical profile. No enlargement of the true cut is needed. -/
theorem Profile.short_cut {k : Nat} (large : 47≤k) (profile : Profile k)
    {s i j t : Nat} (above : base k<s) (upper : s≤order k)
    (few : t≤25) (mass : i+j=s+t)
    (left : quarterCeil s+7≤i) (right : quarterCeil s+7≤j) :
    profile.cap i+profile.cap j≤profile.cap s := by
  let padded := i+(25-t)
  let first := min padded j
  let last := max padded j
  have big : 26≤quarterCeil s := by unfold base at above;unfold quarterCeil;omega
  have joined : padded+j=s+25 := by dsimp only [padded];omega
  have split : first+last=s+25 := by
    by_cases ordered : padded≤j
    · simpa only [first,last,Nat.min_eq_left ordered,Nat.max_eq_right ordered] using joined
    have reverse : j≤padded := by omega
    simpa only [first,last,Nat.min_eq_right reverse,Nat.max_eq_left reverse,Nat.add_comm] using joined
  have firstLo : max 26 (quarterCeil s+7)≤first := by
    apply Nat.le_min.mpr
    constructor <;> apply Nat.max_le.mpr <;> (try dsimp only [padded]) <;> omega
  have lastLt : last<s := by
    apply Nat.max_lt.mpr
    constructor <;> omega
  have sorted : first≤last := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  have capLe := profile.cut s first above upper firstLo (by omega)
  rw [show s+25-first=last by omega] at capLe
  have liftLeft := profile.increasing i padded (by dsimp only [padded];omega)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_of_lt lastLt) upper))
  have lifted := Nat.add_le_add_right liftLeft (profile.cap j)
  by_cases ordered : padded≤j
  · exact Nat.le_trans lifted (by
      simpa only [first,last,Nat.min_eq_left ordered,Nat.max_eq_right ordered] using capLe)
  have reverse : j≤padded := by omega
  have shrink : profile.cap j+profile.cap padded≤profile.cap s := by
    simpa only [first,last,Nat.min_eq_right reverse,Nat.max_eq_left reverse] using capLe
  rw [Nat.add_comm] at shrink
  exact Nat.le_trans lifted shrink

#print axioms Profile.short_cut

end Erdos556External.Even47Numerics
