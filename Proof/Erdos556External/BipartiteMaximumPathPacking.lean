module
import all Erdos556.OddWindows
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Ring

/-! Christian Hissibini. The actual maximum family for GRS Lemma 3.
All paths are simple and have opposite-colour ends. The common
vertex list retains full disjointness under later replacements. -/
namespace Erdos556External.BipartiteMaximumPathPacking

open Erdos556.OddWindows SimpleGraph
set_option autoImplicit false
universe u

structure PairedPath {V : Type u} (G : SimpleGraph V) (side : V → Bool) where
  pairs : Nat
  positive : 0<pairs
  path : Path G.Adj (2*pairs)
  phase : ∀ i,side (path.vertex i)=decide (i.val%2=1)

def PairedPath.support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : List V := List.ofFn P.path.vertex

theorem PairedPath.support_nodup {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : P.support.Nodup :=
  List.nodup_ofFn_ofInjective P.path.injective

def supports {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (paths : List (PairedPath G side)) : List V := paths.flatMap PairedPath.support

structure Packing {V : Type u} (G : SimpleGraph V) (side : V → Bool) where
  paths : List (PairedPath G side)
  disjoint : (supports paths).Nodup

namespace Packing

def sizes {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : Packing G side) : List Nat :=
  P.paths.map PairedPath.pairs

def total {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : Packing G side) : Nat := P.sizes.sum

theorem support_length {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) : (supports P.paths).length=2*P.total := by
  have count (xs : List (PairedPath G side)) :
      (supports xs).length=2*(xs.map PairedPath.pairs).sum := by
    induction xs with
    | nil => simp [supports]
    | cons Q qs ih =>
      simp only [supports,List.flatMap_cons,List.length_append,PairedPath.support,List.length_ofFn,
        List.map_cons,List.sum_cons] at *
      omega
  exact count P.paths

private theorem list_positive (xs : List Nat) (pos : ∀ x∈xs,0<x) : xs.length≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun z hz => pos z (List.mem_cons_of_mem x hz))
    have p := pos x List.mem_cons_self
    simp only [List.length_cons,List.sum_cons]
    omega

theorem length_le_total {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) : P.sizes.length≤P.total := by
  apply list_positive
  intro x member
  obtain ⟨Q,_,rfl⟩ := List.mem_map.1 member
  exact Q.positive

private theorem member_le_sum (xs : List Nat) {x : Nat} (member : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at member
  | cons a xs ih =>
    rcases List.mem_cons.1 member with rfl|inside
    · simp
    have h := ih inside
    simp only [List.sum_cons]
    omega

theorem count_le_card {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) : P.total≤Fintype.card V := by
  have count := P.disjoint.length_le_card
  rw [P.support_length] at count
  omega

end Packing

private def code (base : Nat) : Nat → List Nat → Nat
  | 0,_ => 0
  | _,[] => 0
  | cap+1,x::xs => x*base^cap+code base cap xs

private theorem code_nil (base cap : Nat) : code base cap []=0 := by
  cases cap <;> rfl

private theorem code_lt (base : Nat) (positive : 0<base) (cap : Nat) (xs : List Nat)
    (fit : xs.length≤cap) (digits : ∀ x∈xs,x<base) : code base cap xs<base^cap := by
  induction cap generalizing xs with
  | zero => simp [code]
  | succ cap ih =>
    cases xs with
    | nil =>
      rw [code_nil]
      exact pow_pos positive _
    | cons x xs =>
      have tail := ih xs (by simpa using fit) (fun y hy => digits y (List.mem_cons_of_mem x hy))
      have digit : x+1≤base := digits x List.mem_cons_self
      have bound := Nat.mul_le_mul_right (base^cap) digit
      rw [Nat.add_mul,Nat.one_mul,←Nat.pow_succ'] at bound
      change x*base^cap+code base cap xs < base^(cap+1)
      exact (Nat.add_lt_add_left tail _).trans_le bound

private theorem first_larger (base : Nat) (positive : 0<base) (cap : Nat)
    (pre : List Nat) (x y : Nat) (xs ys : List Nat) (better : x<y)
    (oldFits : (pre++x::xs).length≤cap) (newFits : (pre++y::ys).length≤cap)
    (oldDigits : ∀ n∈pre++x::xs,n<base) (newDigits : ∀ n∈pre++y::ys,n<base) :
    code base cap (pre++x::xs)<code base cap (pre++y::ys) := by
  induction pre generalizing cap with
  | nil =>
    cases cap with
    | zero => simp at oldFits
    | succ cap =>
      have tail := code_lt base positive cap xs (by simpa using oldFits)
        (fun n h => oldDigits n (by simp [h]))
      have bound := Nat.mul_le_mul_right (base^cap) (show x+1≤y from better)
      rw [Nat.add_mul,Nat.one_mul] at bound
      simp only [List.nil_append,code]
      omega
  | cons z pre ih =>
    cases cap with
    | zero => simp at oldFits
    | succ cap =>
      have middle := ih cap (by simpa using oldFits) (by simpa using newFits)
        (fun n member => oldDigits n (by simp [member]))
        (fun n member => newDigits n (by simp [member]))
      simpa only [List.cons_append,code] using
        Nat.add_lt_add_left middle (z*base^cap)

private def score {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) : Nat :=
  let n := Fintype.card V
  let base := n+1
  P.total*base^n+code base n P.sizes

private theorem profile_digits {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) (x : Nat) (member : x∈P.sizes) : x<Fintype.card V+1 :=
  Nat.lt_succ_of_le ((Packing.member_le_sum P.sizes member).trans P.count_le_card)

private theorem profile_cap {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) :
    code (Fintype.card V+1) (Fintype.card V) P.sizes < (Fintype.card V+1)^Fintype.card V :=
  code_lt _ (by omega) _ _ (P.length_le_total.trans P.count_le_card) (profile_digits P)

structure Best {V : Type u} (G : SimpleGraph V) (side : V → Bool) where
  current : Packing G side
  covering : ∀ Q : Packing G side,Q.total≤current.total
  first_change : ∀ (Q : Packing G side) (pre oldTail newTail : List Nat) (old next : Nat),
    Q.total=current.total → current.sizes=pre++old::oldTail → Q.sizes=pre++next::newTail → next≤old

/-- Select an actual disjoint family with maximal covered order and
maximum earlier lengths subject to that order. -/
theorem exists_best {V : Type u} [Fintype V] (G : SimpleGraph V) (side : V → Bool) :
    Nonempty (Best G side) := by
  classical
  let n := Fintype.card V
  let base := n+1
  let unit := base^n
  let allowed : Nat → Prop := fun s => ∃ P : Packing G side,score P=s
  let empty : Packing G side := ⟨[],List.nodup_nil⟩
  have start : allowed 0 := ⟨empty,by simp [score,Packing.total,Packing.sizes,empty,code_nil]⟩
  have scoreBound (P : Packing G side) : score P≤(n+1)*unit := by
    have digits := profile_cap P
    have total := Nat.mul_le_mul_right unit P.count_le_card
    change P.total*unit+code base n P.sizes≤(n+1)*unit
    change code base n P.sizes<unit at digits
    rw [Nat.add_mul,Nat.one_mul]
    exact ((Nat.add_lt_add_left digits _).le).trans (Nat.add_le_add_right total unit)
  obtain ⟨P,value⟩ : allowed (Nat.findGreatest allowed ((n+1)*unit)) :=
    Nat.findGreatest_spec (Nat.zero_le _) start
  have best (Q : Packing G side) : score Q≤score P := by
    rw [value]
    exact Nat.le_findGreatest (scoreBound Q) ⟨Q,rfl⟩
  refine ⟨⟨P,?_,?_⟩⟩
  · intro Q
    by_contra more
    have first := Nat.mul_le_mul_right unit (show P.total+1≤Q.total by omega)
    have last := profile_cap P
    have optimal := best Q
    change code base n P.sizes<unit at last
    change Q.total*unit+code base n Q.sizes≤P.total*unit+code base n P.sizes at optimal
    rw [Nat.add_mul,Nat.one_mul] at first
    omega
  · intro Q pre oldTail newTail old next totals aProfile bProfile
    by_contra! increase
    have aFit := P.length_le_total.trans P.count_le_card
    have bFit := Q.length_le_total.trans Q.count_le_card
    have aDigits := profile_digits P
    have bDigits := profile_digits Q
    rw [aProfile] at aFit aDigits
    rw [bProfile] at bFit bDigits
    have gain := first_larger base (by dsimp only [base];omega) n pre old next oldTail newTail
      increase aFit bFit aDigits bDigits
    rw [←aProfile,←bProfile] at gain
    have compare := best Q
    change Q.total*unit+code base n Q.sizes≤P.total*unit+code base n P.sizes at compare
    rw [totals] at compare
    omega

#check exists_best
#print axioms exists_best

end Erdos556External.BipartiteMaximumPathPacking
