module
import all Erdos556External.HamiltonianChordGeometry

/-! Private #556, Christian Hissibini. Károlyi--Rosta2001 Proposition4.2.
Necessary consumer: recruitment of an alternating path for a long mono
cycle. The actual maximal cycle remains supplied in this local lemma;
its recruitment from an arbitrary colouring is a separate OPEN obligation.
WIP, not independently admitted.
-/
namespace Erdos556External.MaximalCycleWindows
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem snoc_avoids {N d : Nat} {G : Graph N} {a b : Fin N}
    (P : G.SimplePath d a b) (finish : Fin N) (fresh : ∀ i,P.vertex i≠finish)
    (edge : G.Adj b finish) (v : Fin N) (old : ∀ i,P.vertex i≠v) (last : finish≠v) :
    ∀ i,(P.snoc finish fresh edge).vertex i≠v := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Graph.SimplePath.snoc,Fin.lastCases_last] using last
  | cast i => simpa only [Graph.SimplePath.snoc,Fin.lastCases_castSucc] using old i

private theorem no_consecutive_contacts {N L : Nat} (four : 4≤L) (G : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬G.HasCycleAtLeast (L+1)) (w : Fin N) (outside : ∀ i,cycle i≠w)
    (i : Fin L) (first : G.Adj w (cycle i)) : ¬G.Adj w (cycle (cycleStep i 1)) := by
  intro second
  let initial := Graph.SimplePath.one (G.symmetric first)
  have fresh : ∀ j,initial.vertex j≠cycle (cycleStep i 1) := by
    intro j equal
    change (if j.val=0 then cycle i else w)=cycle (cycleStep i 1) at equal
    split at equal
    · exact Erdos556.next_ne (by omega) i (distinct equal)
    · exact outside _ equal.symm
  let path := initial.snoc (cycle (cycleStep i 1)) fresh second
  have internal : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠cycle t := by
    intro j positive before t
    have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
    rw [location]
    simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,initial,Graph.SimplePath.one,
      ite_eq_right (show ¬(1 : Nat)=0 by decide)] using Ne.symm (outside t)
  have impossible := G.longestCycle_ear_bound cycle distinct rim maximal i 1 (by omega) (by omega)
    (by omega) path internal
  omega

private theorem switch_two_exterior {N L : Nat} (four : 4≤L) (G : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (base : Fin L) (u v : Fin N) (uOutside : ∀ i,cycle i≠u) (vOutside : ∀ i,cycle i≠v)
    (different : u≠v)
    (u0 : G.Adj u (cycle (cycleStep base 0))) (u2 : G.Adj u (cycle (cycleStep base 2)))
    (v1 : G.Adj v (cycle (cycleStep base 1))) (v3 : G.Adj v (cycle (cycleStep base 3))) :
    ContainsExact G (L+2) := by
  let x := fun j => cycle (cycleStep base j)
  have zeroStep : cycleStep base 0=base := by
    apply Fin.ext
    change (base.val+0)%L=base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
  have turn : cycleStep (cycleStep base 3) (L-3)=cycleStep base 0 := by
    rw [cycleStep_add,show 3+(L-3)=L by omega,cycleStep_period,zeroStep]
  let arc := (G.path_along_cycle cycle distinct rim (cycleStep base 3)
    (l:=L-3) (by omega)).reframe rfl (congrArg cycle turn)
  have arcOutside (w : Fin N) (outside : ∀ i,cycle i≠w) : ∀ i,arc.vertex i≠w := by
    intro i
    exact outside _
  have arcAvoid (j : Nat) (positive : 1≤j) (small : j≤2) : ∀ i,arc.vertex i≠x j := by
    intro i equal
    have bound := i.isLt
    change cycle (cycleStep (cycleStep base 3) i.val)=cycle (cycleStep base j) at equal
    have shifted := distinct equal
    rw [cycleStep_add] at shifted
    let position : Fin L := ⟨(3+i.val)%L,Nat.mod_lt _ (by omega)⟩
    let target : Fin L := ⟨j,by omega⟩
    have normal : cycleStep base position.val=cycleStep base (3+i.val) := by
      apply Fin.ext
      exact Nat.add_mod_mod _ _ _
    have indices := cycleRotation_injective base (show cycleStep base position.val=cycleStep base target.val from normal.trans shifted)
    have values := congrArg (fun q : Fin L => q.val) indices
    change (3+i.val)%L=j at values
    by_cases boundary : 3+i.val=L
    · rw [boundary,Nat.mod_self] at values;omega
    · rw [Nat.mod_eq_of_lt (show 3+i.val<L by omega)] at values;omega
  have arcU := arcOutside u uOutside
  let first := arc.snoc u arcU (G.symmetric u0)
  have firstAvoid2 : ∀ i,first.vertex i≠x 2 :=
    snoc_avoids arc u arcU (G.symmetric u0) _ (arcAvoid 2 (by omega) (by omega))
      (Ne.symm (uOutside _))
  let second := first.snoc (x 2) firstAvoid2 u2
  have x2x1 : x 2≠x 1 := by
    intro equal
    have indices := cycleRotation_injective base (show cycleStep base (⟨2,by omega⟩ : Fin L).val=
      cycleStep base (⟨1,by omega⟩ : Fin L).val from distinct equal)
    have values := congrArg (fun q : Fin L => q.val) indices
    change 2=1 at values
    omega
  have firstAvoid1 : ∀ i,first.vertex i≠x 1 :=
    snoc_avoids arc u arcU (G.symmetric u0) _ (arcAvoid 1 (by omega) (by omega))
      (Ne.symm (uOutside _))
  have secondAvoid1 : ∀ i,second.vertex i≠x 1 :=
    snoc_avoids first (x 2) firstAvoid2 u2 _ firstAvoid1 x2x1
  have backwards : G.Adj (x 2) (x 1) := by
    have edge := G.symmetric (rim (cycleStep base 1))
    rw [cycleStep_add] at edge
    exact edge
  let third := second.snoc (x 1) secondAvoid1 backwards
  have firstAvoidV : ∀ i,first.vertex i≠v :=
    snoc_avoids arc u arcU (G.symmetric u0) v (arcOutside v vOutside) different
  have secondAvoidV : ∀ i,second.vertex i≠v :=
    snoc_avoids first (x 2) firstAvoid2 u2 v firstAvoidV (vOutside _)
  have thirdAvoidV : ∀ i,third.vertex i≠v :=
    snoc_avoids second (x 1) secondAvoid1 backwards v secondAvoidV (vOutside _)
  let full := third.snoc v thirdAvoidV (G.symmetric v1)
  have actual : ContainsExact G (L-3+1+1+1+1+1) :=
    ⟨full.vertex,full.injective,G.cycle_embedding_of_closed_path full v3⟩
  have length : L-3+1+1+1+1+1=L+2 := by omega
  rwa [length] at actual

theorem four_consecutive_have_common_complement_neighbour {N L : Nat}
    (four : 4≤L) (G H : Graph N) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬G.HasCycleAtLeast (L+1))
    (u v : Fin N) (uOutside : ∀ i,cycle i≠u) (vOutside : ∀ i,cycle i≠v)
    (different : u≠v) (base : Fin L) :
    ∃ j : Fin 4,H.Adj u (cycle (cycleStep base j.val)) ∧ H.Adj v (cycle (cycleStep base j.val)) := by
  classical
  apply Classical.byContradiction
  intro failed
  let x := fun j => cycle (cycleStep base j)
  have recruit (j : Fin 4) : G.Adj u (x j.val) ∨ G.Adj v (x j.val) := by
    rcases covers u (x j.val) (Ne.symm (uOutside _)) with red | blue
    · exact Or.inl red
    · rcases covers v (x j.val) (Ne.symm (vOutside _)) with red | other
      · exact Or.inr red
      · exact False.elim (failed ⟨j,blue,other⟩)
  have noU (j : Nat) (red : G.Adj u (x j)) : ¬G.Adj u (x (j+1)) := by
    have reject := no_consecutive_contacts four G cycle distinct rim maximal u uOutside (cycleStep base j) red
    simpa only [cycleStep_add] using reject
  have noV (j : Nat) (red : G.Adj v (x j)) : ¬G.Adj v (x (j+1)) := by
    have reject := no_consecutive_contacts four G cycle distinct rim maximal v vOutside (cycleStep base j) red
    simpa only [cycleStep_add] using reject
  have contradiction (w z : Fin N) (wOut : ∀ i,cycle i≠w) (zOut : ∀ i,cycle i≠z) (apart : w≠z)
      (w0 : G.Adj w (x 0)) (w2 : G.Adj w (x 2)) (z1 : G.Adj z (x 1)) (z3 : G.Adj z (x 3)) : False := by
    obtain ⟨vertices,verticesDistinct,edges⟩ := switch_two_exterior four G cycle distinct rim base w z
      wOut zOut apart w0 w2 z1 z3
    exact maximal ⟨L+2,by omega,vertices,verticesDistinct,edges⟩
  rcases recruit 0 with u0 | v0
  · have v1 := (recruit 1).resolve_left (noU 0 u0)
    have u2 := (recruit 2).resolve_right (noV 1 v1)
    have v3 := (recruit 3).resolve_left (noU 2 u2)
    exact contradiction u v uOutside vOutside different u0 u2 v1 v3
  · have u1 := (recruit 1).resolve_right (noV 0 v0)
    have v2 := (recruit 2).resolve_left (noU 1 u1)
    have u3 := (recruit 3).resolve_right (noV 2 v2)
    exact contradiction v u vOutside uOutside (Ne.symm different) v0 v2 u1 u3

#check four_consecutive_have_common_complement_neighbour
#print axioms four_consecutive_have_common_complement_neighbour
end Erdos556External.MaximalCycleWindows
