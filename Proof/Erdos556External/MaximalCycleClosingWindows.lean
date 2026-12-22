module
import all Erdos556External.MaximalCycleReplacement

/-! Private #556, Christian Hissibini. Necessary KR4.4 attachment producer.
A red exterior edge forces a common blue contact in two consecutive
actual cycle positions. This sufficient local version is proved directly,
not imported as a literature assumption. Candidate, not admitted.
-/
namespace Erdos556External.MaximalCycleClosingWindows
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem no_three_edge_ear {N L : Nat} (four : 4≤L) (R : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L) (u v : Fin N)
    (uOutside : ∀ i,u≠cycle i) (vOutside : ∀ i,v≠cycle i) (different : u≠v)
    (first : R.Adj (cycle base) u) (middle : R.Adj u v)
    (last : R.Adj v (cycle (cycleStep base 1))) : False := by
  let initial := Graph.SimplePath.one first
  have vFresh : ∀ i,initial.vertex i≠v := by
    intro i equal
    change (if i.val=0 then cycle base else u)=v at equal
    split at equal
    · exact vOutside _ equal.symm
    · exact different equal
  let next := initial.snoc v vFresh middle
  have nextFresh : ∀ i,next.vertex i≠cycle (cycleStep base 1) := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [next,Graph.SimplePath.snoc,Fin.lastCases_last] using vOutside (cycleStep base 1)
    | cast i =>
      simp only [next,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      change (if i.val=0 then cycle base else u)≠cycle (cycleStep base 1)
      split
      · exact fun equal => Erdos556.next_ne (by omega) base (distinct equal)
      · exact uOutside _
  let path := next.snoc (cycle (cycleStep base 1)) nextFresh last
  have interior : ∀ i,0<i.val → i.val<3 → ∀ j,path.vertex i≠cycle j := by
    intro i positive before j
    by_cases first : i.val=1
    · have index : i=((⟨1,by decide⟩ : Fin 2).castSucc).castSucc := Fin.ext first
      rw [index]
      simpa only [path,next,Graph.SimplePath.snoc,Fin.lastCases_castSucc,initial,Graph.SimplePath.one,
        ite_eq_right (by decide : ¬(1 : Nat)=0)] using uOutside j
    · have index : i=(Fin.last 2).castSucc := Fin.ext (show i.val=2 by omega)
      rw [index]
      simpa only [path,next,Graph.SimplePath.snoc,Fin.lastCases_castSucc,Fin.lastCases_last] using vOutside j
  have impossible := R.longestCycle_ear_bound cycle distinct rim maximal base 1
    (by omega) (by omega) (by omega) path interior
  omega

theorem blue_next_to_red {N L : Nat} (four : 4≤L) (R B : Graph N)
    (covers : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L) (u : Fin N)
    (outside : ∀ i,u≠cycle i) (contact : R.Adj u (cycle base)) :
    B.Adj u (cycle (cycleStep base 1)) := by
  rcases covers u _ (outside _) with red | blue
  · let initial := Graph.SimplePath.one (R.symmetric contact)
    have fresh : ∀ i,initial.vertex i≠cycle (cycleStep base 1) := by
      intro i equal
      change (if i.val=0 then cycle base else u)=cycle (cycleStep base 1) at equal
      split at equal
      · exact Erdos556.next_ne (by omega) base (distinct equal)
      · exact outside _ equal
    let path := initial.snoc (cycle (cycleStep base 1)) fresh red
    have interior : ∀ i,0<i.val → i.val<2 → ∀ j,path.vertex i≠cycle j := by
      intro i positive before j
      have index : i=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show i.val=1 by omega)
      rw [index]
      simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,initial,Graph.SimplePath.one,
        ite_eq_right (by decide : ¬(1 : Nat)=0)] using outside j
    have impossible := R.longestCycle_ear_bound cycle distinct rim maximal base 1
      (by omega) (by omega) (by omega) path interior
    omega
  · exact blue

theorem common_two_from_red_exterior_edge {N L : Nat} (four : 4≤L) (R B : Graph N)
    (covers : ∀ x y,x≠y → R.Adj x y ∨ B.Adj x y)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L) (u v : Fin N)
    (uOutside : ∀ i,u≠cycle i) (vOutside : ∀ i,v≠cycle i) (different : u≠v)
    (redEdge : R.Adj u v) :
    ∃ j : Fin 2,B.Adj u (cycle (cycleStep base j.val)) ∧ B.Adj v (cycle (cycleStep base j.val)) := by
  have zero : cycleStep base 0=base := by
    apply Fin.ext
    change (base.val+0)%L=base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
  apply Classical.byContradiction
  intro missing
  have notZero : ¬(B.Adj u (cycle base) ∧ B.Adj v (cycle base)) := by
    intro edges
    apply missing
    refine ⟨(0 : Fin 2),?_⟩
    change B.Adj u (cycle (cycleStep base 0)) ∧ B.Adj v (cycle (cycleStep base 0))
    rw [zero]
    exact edges
  have notOne : ¬(B.Adj u (cycle (cycleStep base 1)) ∧ B.Adj v (cycle (cycleStep base 1))) :=
    fun edges => missing ⟨1,edges⟩
  rcases covers u (cycle base) (uOutside _) with redU | blueU
  · have blueU1 := blue_next_to_red four R B covers cycle distinct rim maximal base u uOutside redU
    have redV1 : R.Adj v (cycle (cycleStep base 1)) := by
      rcases covers v _ (vOutside _) with red | blue
      · exact red
      · exact False.elim (notOne ⟨blueU1,blue⟩)
    exact no_three_edge_ear four R cycle distinct rim maximal base u v uOutside vOutside different
      (R.symmetric redU) redEdge redV1
  · have redV : R.Adj v (cycle base) := by
      rcases covers v _ (vOutside _) with red | blue
      · exact red
      · exact False.elim (notZero ⟨blueU,blue⟩)
    have blueV1 := blue_next_to_red four R B covers cycle distinct rim maximal base v vOutside redV
    have redU1 : R.Adj u (cycle (cycleStep base 1)) := by
      rcases covers u _ (uOutside _) with red | blue
      · exact red
      · exact False.elim (notOne ⟨blue,blueV1⟩)
    exact no_three_edge_ear four R cycle distinct rim maximal base v u vOutside uOutside (Ne.symm different)
      (R.symmetric redV) (R.symmetric redEdge) redU1

#check common_two_from_red_exterior_edge
end Erdos556External.MaximalCycleClosingWindows
