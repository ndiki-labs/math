module
import Mathlib.Data.Fin.Tuple.Basic
import all CroppedUnorderedGapBudget
import all ShortExteriorSplice
import all C13ChordCover

/-! Contacts of six selected rows of an exterior path on eight vertices.
    The flag numbers record the three possible nonconsecutive edges. -/
namespace Erdos556External.C14Seven
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

def row (f : Fin 8) (a : Fin 6) : Fin 8 :=
  if f=7 then ⟨a.val+a.val/3+a.val/5,by omega⟩ else ⟨a.val/2*3+a.val%2,by omega⟩

def step (f : Fin 8) (a b : Fin 8) : Prop :=
  a.val+1=b.val ∨ (f.val.testBit 0=true ∧ a=0 ∧ b=6) ∨
  (f.val.testBit 1=true ∧ a=0 ∧ b=7) ∨ (f.val.testBit 2=true ∧ a=1 ∧ b=7)

instance (f a b : Fin 8) : Decidable (step f a b) := by unfold step;infer_instance

def adjacent (f a b : Fin 8) : Prop := step f a b ∨ step f b a
instance (f a b : Fin 8) : Decidable (adjacent f a b) := by unfold adjacent;infer_instance

def inside (f : Fin 8) := ∑ a : Fin 6, Fintype.card {b : Fin 8 // adjacent f (row f a) b}

def idx (x y : Fin 6) (d : Nat) := (6*x.val+y.val)*12+d

def decode (code pos : Nat) : Fin 8 :=
  ⟨(code >>> (3*pos+3))%8,Nat.mod_lt _ (by decide)⟩

def valid (f : Fin 8) (code : Nat) (a b : Fin 6) (d : Fin 12) : Prop :=
  let k := code%8
  0<d.val ∧ k≤d.val ∧ d.val≤k+1 ∧ decode code 0=row f a ∧ decode code k=row f b ∧
  Function.Injective (fun i : Fin (k+1)=>decode code i.val) ∧
  ∀ i : Fin k, adjacent f (decode code i.val) (decode code (i.val+1))

instance (f : Fin 8) (code : Nat) (a b : Fin 6) (d : Fin 12) : Decidable (valid f code a b d) := by
  unfold valid Function.Injective
  dsimp only
  infer_instance

def audited (f : Fin 8) (mask : Nat) (data : Array Nat) : Prop :=
  ∀ a b : Fin 6, ∀ d : Fin 12, mask.testBit (idx a b d.val)=true →
    valid f (data[idx a b d.val]?.getD 0) a b d

instance (f : Fin 8) (mask : Nat) (data : Array Nat) : Decidable (audited f mask data) := by
  unfold audited
  infer_instance

abbrev Cell := Fin 72

def line (x : Cell) : Fin 6 := ⟨x.val/12,by omega⟩
def col (x : Cell) : Fin 12 := ⟨x.val%12,Nat.mod_lt _ (by decide)⟩
def packed (a : Fin 6) (j : Fin 12) : Cell := ⟨12*a.val+j.val,by omega⟩
theorem line_packed (a : Fin 6) (j : Fin 12) : line (packed a j)=a :=
  Fin.ext (by unfold line packed;dsimp;omega)
theorem col_packed (a : Fin 6) (j : Fin 12) : col (packed a j)=j :=
  Fin.ext (by unfold col packed;dsimp;omega)

def conflict (mask : Nat) (x y : Cell) : Bool :=
  if x.val%12<y.val%12 then mask.testBit (idx (line x) (line y) (y.val%12-x.val%12))
  else mask.testBit (idx (line y) (line x) (x.val%12-y.val%12))

def pool (mask : Nat) (i : Fin 6) : List Cell :=
  (List.finRange 72).filter fun x=> !(conflict mask x (packed 0 ⟨i.val,by omega⟩)) &&
    !(conflict mask x (packed 5 ⟨i.val+6,by omega⟩))

def admissible (f : Fin 8) (mask : Nat) (data : Array Nat) (i : Fin 6) (b : Nat)
    (cert : C13ChordCover.Certificate Cell) : Prop :=
  audited f mask data ∧ C13ChordCover.checked (conflict mask) (pool mask i) b cert ∧ b + inside f ≤ 23

def budgeted (f : Fin 8) (i : Fin 6) : Prop :=
  ∃ mask data b cert, admissible f mask data i b cert

end Erdos556External.C14Seven
