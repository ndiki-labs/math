module
import all C13ChordCover
import all CroppedUnorderedGapBudget
import all ShortExteriorSplice
namespace Erdos556External.C14Eight

/-! The indices 0..p label the first path, p+1..p+9 the second path.
    A ticket specifies two optional adjacencies and a simple path of length
    p+1 through 13 joining the original endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension

def row (p i a : Nat) := if a<9 then p+1+a else i+(a-6)
def source (p i x : Nat) := row p i (x/(p+10))
def target (p x : Nat) := x%(p+10)
def digit (c j : Nat) := (c >>> (2+5*j))%32

def known (p w i a b : Nat) : Prop :=
  (a+1=b ∧ a≠p ∧ a<p+9) ∨ (a=i ∧ b=p+1) ∨ (a=i+w ∧ b=p+9)
instance (p w i a b : Nat) : Decidable (known p w i a b) := by unfold known;infer_instance

def arc (p w i u v x y a b : Nat) : Prop :=
  known p w i a b ∨ known p w i b a ∨
  (a=u ∧ b=v) ∨ (a=v ∧ b=u) ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)
instance (p w i u v x y a b : Nat) : Decidable (arc p w i u v x y a b) := by
  unfold arc;infer_instance

def certified (p w i u v x y c : Nat) : Prop :=
  let r := p+c%4
  1≤c%4 ∧ r≤13 ∧ digit c 0=0 ∧ digit c r=p ∧
  (∀ j : Fin (r+1), digit c j.val≤p+9) ∧
  Function.Injective (fun j : Fin (r+1)=>digit c j.val) ∧
  ∀ j : Fin r,arc p w i u v x y (digit c j.val) (digit c (j.val+1))
instance (p w i u v x y c : Nat) : Decidable (certified p w i u v x y c) := by
  unfold certified Function.Injective;dsimp only;infer_instance

def reject (p a b : Nat) : Prop :=
  a=b ∨ (p<a ∧ a+2≤b ∧ b≤a+6) ∨ (p<b ∧ b+2≤a ∧ a≤b+6)
instance (p a b : Nat) : Decidable (reject p a b) := by unfold reject;infer_instance

def cellPair (p w i a b c : Nat) : Prop :=
  certified p w i (source p i a) (target p a) (source p i b) (target p b) c
instance (p w i a b c : Nat) : Decidable (cellPair p w i a b c) := by
  unfold cellPair;infer_instance

def readN (data : Array Nat) (x : Nat) : Nat :=
  ((data[x/12]?.getD 0) >>> (1024*(x%12))) % (1 <<< 1024)

def checkStep (p w i u v x y a b : Nat) : Bool :=
  ((a+1==b) && (a != p) && (a<p+9)) || ((a==i) && (b==p+1)) || ((a==i+w) && (b==p+9)) ||
  ((b+1==a) && (b != p) && (b<p+9)) || ((b==i) && (a==p+1)) || ((b==i+w) && (a==p+9)) ||
  ((a==u) && (b==v)) || ((a==v) && (b==u)) || ((a==x) && (b==y)) || ((a==y) && (b==x))

def audit (p w i u v x y c : Nat) : Nat→Nat→Bool
  | 0,mask => (digit c 0≤p+9) && !mask.testBit (digit c 0)
  | j+1,mask =>
    let a := digit c (j+1)
    (a≤p+9) && !mask.testBit a && checkStep p w i u v x y (digit c j) a &&
      audit p w i u v x y c j (mask ||| (1 <<< a))

def valid (p w i u v x y c : Nat) : Bool :=
  let r := p+c%4
  (1≤c%4) && (r≤13) && (digit c 0==0) && (digit c r==p) &&
    audit p w i u v x y c r 0

def cellOK (p w i a b c : Nat) : Bool :=
  valid p w i (source p i a) (target p a) (source p i b) (target p b) c

def pool (p w i n : Nat) (kill : Array Nat) : List Nat :=
  (List.range (n*(p+10))).filter fun a=>
    !decide (reject p (source p i a) (target p a)) && !(cellOK p w i a a (readN kill a))

def conflict (p w i : Nat) (book : Array Nat) (a b : Nat) : Bool :=
  let x := min a b
  let y := max a b
  cellOK p w i x y ((readN book x) >>> (8+80*(readN book y%256)))

def verified (p w i n budget : Nat) : Prop :=
  ∃ kill book groups, C13ChordCover.checked (conflict p w i book) (pool p w i n kill)
    budget (.cover groups)=true

end Erdos556External.C14Eight
