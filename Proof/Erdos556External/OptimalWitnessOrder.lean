module
import all Erdos556.MinimalPathCover

/-! Private #556, Christian Hissibini.
r85, order with bounded weak transitions: count weak steps, choose a
minimum among actual simple orders, and certify the two-cut reversal.
This module is a structural list proof and needs no enumeration of graphs.
-/
namespace Erdos556External.OptimalWitnessOrder

open Erdos556 Erdos556Splices
universe u

def weakCount {V : Type u} (weak : V → V → Bool) : List V → Nat
  | [] => 0
  | [_] => 0
  | x::y::xs => (if weak x y then 1 else 0)+weakCount weak (y::xs)

theorem weakCount_append {V : Type u} (weak : V → V → Bool)
    (left right : List V) (a b : V)
    (last : left.getLast?=some a) (first : right.head?=some b) :
    weakCount weak (left++right)=weakCount weak left+weakCount weak right+
      (if weak a b then 1 else 0) := by
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp first
  induction left with
  | nil => simp at last
  | cons x xs ih =>
    cases xs with
    | nil =>
      have same : x=a := by simpa using last
      subst a
      simp [weakCount,Nat.add_comm]
    | cons y ys =>
      have tailLast : (y::ys).getLast?=some a := by simpa using last
      have h := ih tailLast
      simp only [List.cons_append,weakCount] at h ⊢
      omega

theorem weakCount_reverse {V : Type u} (weak : V → V → Bool)
    (symmetric : ∀ x y, weak x y=weak y x) (vertices : List V) :
    weakCount weak vertices.reverse=weakCount weak vertices := by
  induction vertices with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have last : (y::ys).reverse.getLast?=some y := by simp
      have count := weakCount_append weak (y::ys).reverse [x] y x last rfl
      rw [List.reverse_cons,count,ih]
      simp only [weakCount,symmetric y x]
      omega

def Good {V : Type u} (edge : V → V → Prop) (family : List V) (first last : V)
    (order : List V) : Prop :=
  order.Perm family ∧ Simple edge order ∧ order.head?=some first ∧ order.getLast?=some last

theorem minimum_weak_order {V : Type u} (edge : V → V → Prop) (weak : V → V → Bool)
    (family : List V) (first last : V) (existsOrder : ∃ order,Good edge family first last order) :
    ∃ order,Good edge family first last order ∧
      ∀ other,Good edge family first last other → weakCount weak order ≤ weakCount weak other := by
  obtain ⟨initial,good⟩ := existsOrder
  obtain ⟨n,⟨order,ordered,count⟩,minimal⟩ := MinimalPathCover.exists_least
    (fun n => ∃ order,Good edge family first last order ∧ weakCount weak order=n)
    ⟨weakCount weak initial,initial,good,rfl⟩
  refine ⟨order,ordered,?_⟩
  intro other otherGood
  apply Nat.le_of_not_lt
  intro smaller
  exact minimal (weakCount weak other) (by omega) ⟨other,otherGood,rfl⟩

theorem two_cut_reversal {V : Type u} (edge : V → V → Prop) (weak : V → V → Bool)
    (edgeSymm : ∀ {x y},edge x y → edge y x)
    (weakSymm : ∀ x y,weak x y=weak y x)
    (left middle right : List V) (first last a b c d : V)
    (simple : Simple edge (left++middle++right))
    (start : left.head?=some first) (finish : right.getLast?=some last)
    (leftEnd : left.getLast?=some a) (middleStart : middle.head?=some b)
    (middleEnd : middle.getLast?=some c) (rightStart : right.head?=some d)
    (oldOne : weak a b=true) (oldTwo : weak c d=true)
    (newStrong : weak a c=false) (newOne : edge a c) (newTwo : edge b d) :
    let changed := left++middle.reverse++right
    Simple edge changed ∧ changed.Perm (left++middle++right) ∧
      changed.head?=some first ∧ changed.getLast?=some last ∧
      weakCount weak changed < weakCount weak (left++middle++right) := by
  have split := CyclicOpening.simple_split (left++middle) right simple
  have firstSplit := CyclicOpening.simple_split left middle split.1
  have permutation : (left++middle.reverse++right).Perm (left++middle++right) :=
    ((List.Perm.refl left).append (List.reverse_perm middle)).append (List.Perm.refl right)
  have reversedFirst : middle.reverse.head?=some c := by simpa using middleEnd
  have reversedLast : middle.reverse.getLast?=some b := by simpa using middleStart
  have joined := joinChain firstSplit.1.2 (PivotOpening.reverseChain edgeSymm firstSplit.2.2)
    leftEnd reversedFirst newOne
  have joinedEnd : (left++middle.reverse).getLast?=some b := by
    simp [List.getLast?_append,reversedLast]
  have chain := joinChain joined split.2.2 joinedEnd rightStart newTwo
  refine ⟨⟨permutation.symm.nodup simple.1,chain⟩,permutation,?_,?_,?_⟩
  · simp [List.head?_append,start]
  · simp [List.getLast?_append,finish]
  · have oldMid := weakCount_append weak left middle a b leftEnd middleStart
    have oldEnd : (left++middle).getLast?=some c := by simp [List.getLast?_append,middleEnd]
    have oldTotal := weakCount_append weak (left++middle) right c d oldEnd rightStart
    have newMid := weakCount_append weak left middle.reverse a c leftEnd reversedFirst
    have newTotal := weakCount_append weak (left++middle.reverse) right b d joinedEnd rightStart
    have reversed := weakCount_reverse weak weakSymm middle
    rw [oldOne] at oldMid
    rw [oldTwo] at oldTotal
    rw [newStrong] at newMid
    simp at oldMid oldTotal newMid
    have lastWeak : (if weak b d then 1 else 0) ≤ 1 := by cases weak b d <;> decide
    simp only [List.append_assoc] at oldTotal newTotal ⊢
    omega

#check minimum_weak_order
#print axioms minimum_weak_order
#check two_cut_reversal
#print axioms two_cut_reversal

end Erdos556External.OptimalWitnessOrder
