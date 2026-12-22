module
import all RamseyC9.KopylovNine
import all Erdos556External.ExteriorBlockReduction

/-! Private #556, Christian Hissibini.
Bondy1971 strict-quarter route, shortening a Hamiltonian cycle.
Two actual chords replace the two arcs and skip exactly one vertex.
Named consumer: existence of C_(n-1) above the quarter edge threshold.
No pancyclicity, density theorem or degree-sum lemma is assumed.
-/
namespace Erdos556External.BondyShortening
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem snoc_before {N d : Nat} {G : Graph N} {a b : Fin N}
    (P : G.SimplePath d a b) (v : Fin N) (fresh : ∀ i,P.vertex i ≠ v)
    (edge : G.Adj b v) (i : Fin (d+2)) (before : i.val < d+1) :
    (P.snoc v fresh edge).vertex i=P.vertex ⟨i.val,before⟩ := by
  have cast : i=(⟨i.val,before⟩ : Fin (d+1)).castSucc := Fin.ext rfl
  exact (congrArg (P.snoc v fresh edge).vertex cast).trans (by
    simp only [Graph.SimplePath.snoc,Fin.lastCases_castSucc])

theorem two_chord_shortening {N n : Nat} (G : Graph N) (four : 4 ≤ n)
    (cycle : Fin n → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1))) (j : Fin n)
    (first : G.Adj (cycle ⟨n-1,by omega⟩) (cycle j))
    (second : G.Adj (cycle ⟨0,by omega⟩) (cycle (cycleStep j 2))) :
    ContainsExact G (n-1) := by
  let zero : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  have notLast : j.val ≠ n-1 := by
    intro same
    have equal : j=last := Fin.ext same
    exact G.loopless _ (by simpa only [equal] using first)
  have notPred : j.val ≠ n-2 := by
    intro same
    have shifted : cycleStep j 2=zero := by
      apply Fin.ext
      change (j.val+2)%n=0
      rw [same,show n-2+2=n by omega,Nat.mod_self]
    exact G.loopless _ (by simpa only [shifted] using second)
  have early : j.val ≤ n-3 := by have := j.isLt;omega
  let twoAfter : Fin n := ⟨j.val+2,by omega⟩
  have step : cycleStep j 2=twoAfter := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by omega)
  rw [step] at second
  have zeroStep : cycleStep zero j.val=j := by
    apply Fin.ext
    change (0+j.val)%n=j.val
    simp only [Nat.zero_add,Nat.mod_eq_of_lt j.isLt]
  let headPath := (G.path_along_cycle cycle injective rim zero j.isLt).reframe rfl
    (congrArg cycle zeroStep)
  have lastFresh : ∀ i,headPath.vertex i ≠ cycle last := by
    intro i same
    change cycle (cycleStep zero i.val)=cycle last at same
    have equal := congrArg (fun x : Fin n => x.val) (injective same)
    change (0+i.val)%n=n-1 at equal
    have bound : i.val < n := by have := i.isLt;omega
    rw [Nat.zero_add,Nat.mod_eq_of_lt bound] at equal
    have := i.isLt
    omega
  let left := headPath.snoc (cycle last) lastFresh (G.symmetric first)
  let l := n-j.val-3
  have finish : cycleStep twoAfter l=last := by
    apply Fin.ext
    change (j.val+2+l)%n=n-1
    have total : j.val+2+l=n-1 := by dsimp only [l];omega
    rw [total,Nat.mod_eq_of_lt (by omega)]
  let tailPath := (G.path_along_cycle cycle injective rim twoAfter
    (show l < n by dsimp only [l];omega)).reframe rfl (congrArg cycle finish)
  have zeroFresh : ∀ i,tailPath.reverse.vertex i ≠ cycle zero := by
    intro i same
    change cycle (cycleStep twoAfter i.rev.val)=cycle zero at same
    have equal := congrArg (fun x : Fin n => x.val) (injective same)
    change (j.val+2+i.rev.val)%n=0 at equal
    have bound : j.val+2+i.rev.val < n := by
      have := i.rev.isLt
      dsimp only [l] at this
      omega
    rw [Nat.mod_eq_of_lt bound] at equal
    omega
  let right := tailPath.reverse.snoc (cycle zero) zeroFresh (G.symmetric second)
  have disjoint : ∀ i q,i.val < j.val+1 → q.val < l+1 → left.vertex i ≠ right.vertex q := by
    intro i q hi hq same
    rw [snoc_before headPath _ lastFresh _ i hi,
      snoc_before tailPath.reverse _ zeroFresh _ q hq] at same
    change cycle (cycleStep zero i.val)=
      cycle (cycleStep twoAfter (⟨q.val,hq⟩ : Fin (l+1)).rev.val) at same
    have equal := congrArg (fun x : Fin n => x.val) (injective same)
    change (0+i.val)%n=(j.val+2+(⟨q.val,hq⟩ : Fin (l+1)).rev.val)%n at equal
    have leftBound : i.val < n := by omega
    have rightBound : j.val+2+(⟨q.val,hq⟩ : Fin (l+1)).rev.val < n := by
      have := (⟨q.val,hq⟩ : Fin (l+1)).rev.isLt
      dsimp only [l] at this
      omega
    rw [Nat.zero_add,Nat.mod_eq_of_lt leftBound,Nat.mod_eq_of_lt rightBound] at equal
    omega
  obtain ⟨vertices,distinct,edges⟩ := G.cycle_of_two_paths left right (by omega) (by omega) disjoint
  have actual : ContainsExact G ((j.val+1)+(l+1)) := ⟨vertices,distinct,edges⟩
  have length : (j.val+1)+(l+1)=n-1 := by dsimp only [l];omega
  rwa [length] at actual

#check two_chord_shortening
#print axioms two_chord_shortening

end Erdos556External.BondyShortening

