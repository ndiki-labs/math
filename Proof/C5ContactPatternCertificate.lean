module
import all C5PositiveShoreIndependence

namespace Erdos556External.C5ContactPatternCertificate

set_option autoImplicit false
set_option maxRecDepth 32768

def hit (mask vertex : Nat) : Bool := mask.testBit vertex

def zeros : List Nat := [0, 1, 2]

def zeroEdge (triangle : Bool) (a b : Nat) : Bool :=
  (a != b) && (triangle || a == 1 || b == 1)

def edgeConflict (x y a b : Nat) : Bool :=
  (hit x a && hit y b) || (hit x b && hit y a)

def conflict (triangle : Bool) (x y : Nat) : Bool :=
  edgeConflict x y 0 1 || edgeConflict x y 1 2 || (triangle && edgeConflict x y 0 2)

def edgeCloses (x y a b c : Nat) : Bool :=
  hit x c && hit y c && edgeConflict x y a b

def closes (triangle : Bool) (x y : Nat) : Bool :=
  edgeCloses x y 0 1 2 || edgeCloses x y 1 2 0 || (triangle && edgeCloses x y 0 2 1)

def contacts (m : Nat) : Nat := (hit m 0).toNat + (hit m 1).toNat + (hit m 2).toNat

def families : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | depth + 1, lower => (List.range' lower (8-lower)).flatMap
      (fun head => (families depth head).map (List.cons head))

def slice (patterns : List Nat) (i : Nat) : Nat := patterns[i]?.getD 0

def positions : List Nat := [0, 1, 2, 3, 4, 5]

def pairs : List (Nat × Nat) :=
  positions.flatMap (fun i => (positions.filter (i < ·)).map (fun j => (i,j)))

def triples : List (Nat × Nat × Nat) :=
  positions.flatMap (fun i => (positions.filter (i < ·)).flatMap
    (fun j => (positions.filter (j < ·)).map (fun k => (i,j,k))))

def twoWitnesses (patterns : List Nat) : Bool :=
  zeros.all (fun z => decide (2 ≤ (patterns.filter (fun m => hit m z)).length))

def noCycle (triangle : Bool) (patterns : List Nat) : Bool :=
  pairs.all (fun (i,j) => !(closes triangle (slice patterns i) (slice patterns j)))

def tripleWitness (triangle : Bool) (patterns : List Nat) (i j k : Nat) : Bool :=
  let x := slice patterns i
  let y := slice patterns j
  let z := slice patterns k
  conflict triangle x y && conflict triangle x z && conflict triangle y z &&
    decide (contacts x + contacts y + contacts z ≤ 6)

def pairWitness (triangle : Bool) (patterns : List Nat) (i j k l : Nat) : Bool :=
  let x := slice patterns i
  let y := slice patterns j
  let z := slice patterns k
  let w := slice patterns l
  (i != k) && (i != l) && (j != k) && (j != l) &&
    conflict triangle x y && conflict triangle z w &&
    decide (contacts x + contacts y + contacts z + contacts w ≤ 6)

def witness (triangle : Bool) (patterns : List Nat) : Bool :=
  triples.any (fun (i,j,k) => tripleWitness triangle patterns i j k) ||
  pairs.any (fun (i,j) => pairs.any (fun (k,l) => pairWitness triangle patterns i j k l))

private def checked (triangle : Bool) (a b : Nat) : Bool :=
  (families 4 b).all (fun tail =>
    let patterns := a :: b :: tail
    !(twoWitnesses patterns && noCycle triangle patterns) || witness triangle patterns)

private theorem digit (n : Nat) (small : n < 8) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega

set_option maxHeartbeats 0 in
private theorem checked_all (triangle : Bool) (a b : Nat)
    (ab : a ≤ b) (bSmall : b < 8) : checked triangle a b = true := by
  have aSmall : a < 8 := by omega
  cases triangle <;>
    rcases digit a aSmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases digit b bSmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | decide +kernel

theorem normalize (patterns : List Nat) (lower : Nat) (ordered : patterns.Pairwise (· ≤ ·))
    (within : ∀ m ∈ patterns, lower ≤ m ∧ m < 8) :
    patterns ∈ families patterns.length lower := by
  induction patterns generalizing lower with
  | nil => simp [families]
  | cons head tail ih =>
    have orderedTail := List.pairwise_cons.mp ordered
    have first := within head List.mem_cons_self
    have below (m : Nat) (hm : m ∈ tail) : head ≤ m ∧ m < 8 :=
      ⟨orderedTail.1 m hm, (within m (List.mem_cons_of_mem _ hm)).2⟩
    apply List.mem_flatMap.mpr
    refine ⟨head, ?_, List.mem_map.mpr ⟨tail, ih head orderedTail.2 below, rfl⟩⟩
    rw [List.mem_range']
    exact ⟨head-lower, by omega, by simp; omega⟩

theorem find (triangle : Bool) (patterns : List Nat) (six : patterns.length = 6)
    (ordered : patterns.Pairwise (· ≤ ·)) (bounded : ∀ m ∈ patterns, m < 8)
    (twice : twoWitnesses patterns = true) (free : noCycle triangle patterns = true) :
    witness triangle patterns = true := by
  cases patterns with
  | nil => simp at six
  | cons a rest =>
    cases rest with
    | nil => simp at six
    | cons b tail =>
      have size : tail.length = 4 := by simpa using six
      have headOrder := List.pairwise_cons.mp ordered
      have ab := headOrder.1 b List.mem_cons_self
      have tailOrder := List.pairwise_cons.mp headOrder.2
      have member := normalize tail b tailOrder.2 (fun m hm =>
        ⟨tailOrder.1 m hm, bounded m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))⟩)
      rw [size] at member
      have all := checked_all triangle a b ab (bounded b (List.mem_cons_of_mem _ List.mem_cons_self))
      have check := List.all_eq_true.mp all tail member
      simpa [twice, free] using check

end Erdos556External.C5ContactPatternCertificate

#print axioms Erdos556External.C5ContactPatternCertificate.find
