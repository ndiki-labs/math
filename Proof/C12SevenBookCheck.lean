module
import all C13ChordCover
import all CroppedUnorderedGapBudget
import all ShortExteriorSplice

namespace Erdos556External.C12Seven
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension

/-! The label p+9 designates one vertex outside both paths. A path certificate
    either extends P or shortens Q. In the latter case all its labels must exceed p. -/
def row (rows a : Nat) := (rows >>> (5*a))%32
def source (p rows x : Nat) := row rows (x/(p+9))
def target (p x : Nat) := x%(p+9)
def digit (c j : Nat) := (c >>> (4+5*j))%32

def known (p pivot h k a b : Nat) : Prop :=
  (a+1=b ∧ a≠p ∧ a<p+8) ∨ (a=pivot ∧ b=p+1) ∨ (a=pivot+5 ∧ b=p+8) ∨ (a=h ∧ b=k)

def arc (p pivot h k u v x y a b : Nat) : Prop :=
  known p pivot h k a b ∨ known p pivot h k b a ∨
  (a=u ∧ b=v) ∨ (a=v ∧ b=u) ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)

def reject (mask a b : Nat) : Prop :=
  a=b ∨ mask.testBit (20*a+b)=true
instance (mask a b : Nat) : Decidable (reject mask a b) := by unfold reject;infer_instance

def mark (a b : Nat) := (1 <<< (20*a+b)) ||| (1 <<< (20*b+a))

def readN (data : Array Nat) (x : Nat) : Nat :=
  ((data[x/12]?.getD 0) >>> (1024*(x%12))) % (1 <<< 1024)

def checkStep (p pivot h k u v x y a b : Nat) : Bool :=
  ((a+1==b) && (a != p) && (a<p+8)) || ((a==pivot) && (b==p+1)) || ((a==pivot+5) && (b==p+8)) ||
  ((a==h) && (b==k)) ||
  ((b+1==a) && (b != p) && (b<p+8)) || ((b==pivot) && (a==p+1)) || ((b==pivot+5) && (a==p+8)) ||
  ((b==h) && (a==k)) ||
  ((a==u) && (b==v)) || ((a==v) && (b==u)) || ((a==x) && (b==y)) || ((a==y) && (b==x))

def audit (p pivot h k u v x y lo hi c : Nat) : Nat→Nat→Bool
  | 0,mask => ((lo≤digit c 0) && (digit c 0≤hi)) && !mask.testBit (digit c 0)
  | j+1,mask =>
    let a := digit c (j+1)
    ((lo≤a) && (a≤hi)) && !mask.testBit a && checkStep p pivot h k u v x y (digit c j) a &&
      audit p pivot h k u v x y lo hi c j (mask ||| (1 <<< a))

def valid (p pivot h k u v x y hi c : Nat) : Bool :=
  let r := c%16
  if digit c 0=0 then
    (p<r) && (r≤11) && (digit c r==p) && audit p pivot h k u v x y 0 hi c r 0
  else
    (3≤r) && (r≤6) && (digit c 0==p+1) && (digit c r==p+8) &&
      audit p pivot h k u v x y (p+1) hi c r 0

def cellOK (p pivot h k rows a b c : Nat) : Bool :=
  valid p pivot h k (source p rows a) (target p a) (source p rows b) (target p b) (p+8) c

def pool (p pivot h k rows n mask : Nat) (kill : Array Nat) : List Nat :=
  (List.range (n*(p+9))).filter fun a=>
    !decide (reject mask (source p rows a) (target p a)) && !(cellOK p pivot h k rows a a (readN kill a))

def conflict (p pivot h k rows : Nat) (book : Array Nat) (a b : Nat) : Bool :=
  let x := min a b
  let y := max a b
  cellOK p pivot h k rows x y ((readN book x) >>> (8+80*(readN book y%256)))

def budget (p n : Nat) := if n=3 then p-1 else p+9+8*(n-4)

def covers (p pivot h k n rows mask : Nat) (ext kill book : Array Nat) (groups : List (List Nat)) : Prop :=
  h≤p+8 ∧ k≤p+8 ∧ 3≤n ∧
  (∀ a : Fin n,row rows a.val≤p+8) ∧
  (∀ a b : Fin n,a.val<b.val→
      valid p pivot h k (row rows a.val) (p+9) (row rows b.val) (p+9) (p+9)
        (readN ext (a.val*n+b.val))=true) ∧
  C13ChordCover.checked (conflict p pivot h k rows book) (pool p pivot h k rows n mask kill)
    (budget p n) (.cover groups)=true

instance (p pivot h k n rows mask : Nat) (ext kill book : Array Nat) (groups : List (List Nat)) :
    Decidable (covers p pivot h k n rows mask ext kill book groups) := by unfold covers;infer_instance

def verified (p pivot h k mask : Nat) : Prop :=
  ∃ n rows ext kill book groups, covers p pivot h k n rows mask ext kill book groups

inductive Chain (p pivot : Nat) : Nat → Prop where
  | stop {mask : Nat} (proof : verified p pivot 0 1 mask) : Chain p pivot mask
  | next {mask h k : Nat} (proof : verified p pivot h k mask)
      (rest : Chain p pivot (mask ||| mark h k)) : Chain p pivot mask

end Erdos556External.C12Seven
