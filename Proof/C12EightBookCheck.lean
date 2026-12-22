module
import all C13ChordCover
import all CroppedUnorderedGapBudget
import all ShortExteriorSplice
namespace Erdos556External.C12Eight

/-! The indices 0..p label the first path, p+1..p+9 the second path.
    A ticket specifies two optional adjacencies and a simple path of length
    p+1 through 11 joining the original endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension

def row (p mode a : Nat) := if a<9 then p+1+a else if mode=1 then p+9 else p+1
def source (p mode x : Nat) := row p mode (x/(p+10))
def target (p x : Nat) := x%(p+10)
def digit (c j : Nat) := (c >>> (2+5*j))%32

def known (p pivot mode a b : Nat) : Prop :=
  (a+1=b ∧ a≠p ∧ a<p+9) ∨ (a=pivot ∧ b=p+1) ∨ (a=pivot+5 ∧ b=p+9) ∨
  (mode=1 ∧ a=p+1 ∧ b=p+8) ∨ (mode=2 ∧ a=p+2 ∧ b=p+9)
instance (p pivot mode a b : Nat) : Decidable (known p pivot mode a b) := by unfold known;infer_instance

def arc (p pivot mode u v x y a b : Nat) : Prop :=
  known p pivot mode a b ∨ known p pivot mode b a ∨
  (a=u ∧ b=v) ∨ (a=v ∧ b=u) ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)
instance (p pivot mode u v x y a b : Nat) : Decidable (arc p pivot mode u v x y a b) := by
  unfold arc;infer_instance

def certified (p pivot mode u v x y c : Nat) : Prop :=
  let r := p+c%4
  1≤c%4 ∧ r≤11 ∧ digit c 0=0 ∧ digit c r=p ∧
  (∀ j : Fin (r+1), digit c j.val≤p+9) ∧
  Function.Injective (fun j : Fin (r+1)=>digit c j.val) ∧
  ∀ j : Fin r,arc p pivot mode u v x y (digit c j.val) (digit c (j.val+1))
instance (p pivot mode u v x y c : Nat) : Decidable (certified p pivot mode u v x y c) := by
  unfold certified Function.Injective;dsimp only;infer_instance

def reject (p mode a b : Nat) : Prop :=
  a=b ∨ (p<a ∧ a+2≤b ∧ b≤a+6) ∨ (p<b ∧ b+2≤a ∧ a≤b+6) ∨
  (mode=0 ∧ ((a=p+1 ∧ b=p+8) ∨ (b=p+1 ∧ a=p+8) ∨
          (a=p+2 ∧ b=p+9) ∨ (b=p+2 ∧ a=p+9)))
instance (p mode a b : Nat) : Decidable (reject p mode a b) := by unfold reject;infer_instance

def cellPair (p pivot mode a b c : Nat) : Prop :=
  certified p pivot mode (source p mode a) (target p a) (source p mode b) (target p b) c
instance (p pivot mode a b c : Nat) : Decidable (cellPair p pivot mode a b c) := by
  unfold cellPair;infer_instance

def readN (data : Array Nat) (x : Nat) : Nat :=
  ((data[x/12]?.getD 0) >>> (1024*(x%12))) % (1 <<< 1024)

def checkStep (p pivot mode u v x y a b : Nat) : Bool :=
  ((a+1==b) && (a != p) && (a<p+9)) || ((a==pivot) && (b==p+1)) || ((a==pivot+5) && (b==p+9)) ||
  ((mode==1) && (a==p+1) && (b==p+8)) || ((mode==2) && (a==p+2) && (b==p+9)) ||
  ((b+1==a) && (b != p) && (b<p+9)) || ((b==pivot) && (a==p+1)) || ((b==pivot+5) && (a==p+9)) ||
  ((mode==1) && (b==p+1) && (a==p+8)) || ((mode==2) && (b==p+2) && (a==p+9)) ||
  ((a==u) && (b==v)) || ((a==v) && (b==u)) || ((a==x) && (b==y)) || ((a==y) && (b==x))

def audit (p pivot mode u v x y c : Nat) : Nat→Nat→Bool
  | 0,mask => (digit c 0≤p+9) && !mask.testBit (digit c 0)
  | j+1,mask =>
    let a := digit c (j+1)
    (a≤p+9) && !mask.testBit a && checkStep p pivot mode u v x y (digit c j) a &&
      audit p pivot mode u v x y c j (mask ||| (1 <<< a))

def valid (p pivot mode u v x y c : Nat) : Bool :=
  let r := p+c%4
  (1≤c%4) && (r≤11) && (digit c 0==0) && (digit c r==p) &&
    audit p pivot mode u v x y c r 0

def cellOK (p pivot mode a b c : Nat) : Bool :=
  valid p pivot mode (source p mode a) (target p a) (source p mode b) (target p b) c

def pool (p pivot mode n : Nat) (kill : Array Nat) : List Nat :=
  (List.range (n*(p+10))).filter fun a=>
    !decide (reject p mode (source p mode a) (target p a)) && !(cellOK p pivot mode a a (readN kill a))

def conflict (p pivot mode : Nat) (book : Array Nat) (a b : Nat) : Bool :=
  let x := min a b
  let y := max a b
  cellOK p pivot mode x y ((readN book x) >>> (8+80*(readN book y%256)))

def verified (p pivot mode n budget : Nat) : Prop :=
  ∃ kill book groups, C13ChordCover.checked (conflict p pivot mode book) (pool p pivot mode n kill)
    budget (.cover groups)=true

end Erdos556External.C12Eight
