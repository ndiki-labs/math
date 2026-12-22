module
import all C28LongChordRoute

namespace Erdos556External.C28ChordBounds
open C28LongChordRoute (Pair Chords)
open SimpleGraph Erdos556.OddWindows
set_option autoImplicit false
universe u

def index {q : Nat} (i j : Fin (q+1)) : Nat :=
  16*min i.val j.val+max i.val j.val

def chord {q : Nat} (mask : Nat) : Chords q :=
  fun i j=>decide (i≠j) && mask.testBit (index i j)

def add {q : Nat} (mask : Nat) (e : Pair q) : Nat :=
  mask ||| (1 <<< index e.1 e.2)

def erase {q : Nat} (mask : Nat) (e : Pair q) : Nat :=
  mask ^^^ (mask &&& (1 <<< index e.1 e.2))

private theorem index_same {q : Nat} (qHigh : q ≤ 9) (i j x y : Fin (q+1))
    (eq : index i j=index x y) : (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
  have hi := i.isLt
  have hj := j.isLt
  have hx := x.isLt
  have hy := y.isLt
  unfold index at eq
  by_cases ij : i.val ≤ j.val <;> by_cases xy : x.val ≤ y.val
  · simp only [Nat.min_eq_left ij,Nat.max_eq_right ij,Nat.min_eq_left xy,Nat.max_eq_right xy] at eq
    exact Or.inl ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · have rev : y.val ≤ x.val := by omega
    simp only [Nat.min_eq_left ij,Nat.max_eq_right ij,Nat.min_eq_right rev,Nat.max_eq_left rev] at eq
    exact Or.inr ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · have rev : j.val ≤ i.val := by omega
    simp only [Nat.min_eq_right rev,Nat.max_eq_left rev,Nat.min_eq_left xy,Nat.max_eq_right xy] at eq
    exact Or.inr ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  have a : j.val ≤ i.val := by omega
  have b : y.val ≤ x.val := by omega
  simp only [Nat.min_eq_right a,Nat.max_eq_left a,Nat.min_eq_right b,Nat.max_eq_left b] at eq
  exact Or.inl ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

private theorem just (a b : Nat) : (1 <<< a).testBit b=decide (b=a) := by
  rw [Nat.testBit_shiftLeft]
  by_cases le : a ≤ b
  · simp only [decide_eq_true le,Bool.true_and]
    have eq : (1 : Nat).testBit (b-a)=true ↔ b=a := by
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      omega
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using eq)
  have ne : b≠a := by omega
  simp only [decide_eq_false le,decide_eq_false ne,Bool.false_and]

theorem add_sound {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (qHigh : q ≤ 9) (mask : Nat) (e : Pair q)
    (known : ∀ i j,chord mask i j=true→G.Adj (Q.vertex i) (Q.vertex j))
    (edge : G.Adj (Q.vertex e.1) (Q.vertex e.2)) :
    ∀ i j,chord (add mask e) i j=true→G.Adj (Q.vertex i) (Q.vertex j) := by
  intro i j h
  simp only [chord,add,Nat.testBit_or,just,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨ne,before|new⟩
  · exact known _ _ (by simp [chord,ne,before])
  rcases index_same qHigh i j e.1 e.2 new with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  exact edge.symm

theorem erase_sound {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (qHigh : q ≤ 9) (mask : Nat) (e : Pair q)
    (allowed : ∀ i j,G.Adj (Q.vertex i) (Q.vertex j)→chord mask i j=true)
    (absent : ¬G.Adj (Q.vertex e.1) (Q.vertex e.2)) :
    ∀ i j,G.Adj (Q.vertex i) (Q.vertex j)→chord (erase mask e) i j=true := by
  intro i j edge
  have before := allowed i j edge
  have neq : index i j≠index e.1 e.2 := by
    intro eq
    rcases index_same qHigh i j e.1 e.2 eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact absent edge
    exact absent edge.symm
  simpa only [chord,erase,Nat.testBit_xor,Nat.testBit_and,just,decide_eq_false neq,
    Bool.and_false,Bool.xor_false] using before

#print axioms add_sound
#print axioms erase_sound
end Erdos556External.C28ChordBounds
