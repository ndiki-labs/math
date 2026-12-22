module
import all RamseyC9.KopylovNine

/-! Private #556, Christian Hissibini. Necessary KR4.4 profile consumer:
two genuine exterior vertices and shifted contacts, no supplied detour.
The actual arc, reversed middle segment, supports and disjointness are
constructed. Candidate, not admitted; finite-profile consumers OPEN.
-/
namespace Erdos556External.ShiftedExteriorDetour
open RamseyC9
set_option autoImplicit false

private theorem snoc_avoids {N d : Nat} {G : Graph N} {a b : Fin N}
    (P : G.SimplePath d a b) (finish : Fin N) (fresh : ∀ i,P.vertex i≠finish)
    (edge : G.Adj b finish) (v : Fin N) (old : ∀ i,P.vertex i≠v) (last : finish≠v) :
    ∀ i,(P.snoc finish fresh edge).vertex i≠v := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Graph.SimplePath.snoc,Fin.lastCases_last] using last
  | cast i => simpa only [Graph.SimplePath.snoc,Fin.lastCases_castSucc] using old i

theorem long_cycle_from_shifted_contacts {N L : Nat} (G : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (base : Fin L) (h k : Nat) (two : 2≤h) (shift : k=h+1 ∨ k=h+2) (small : k<L)
    (u v : Fin N) (uOutside : ∀ i,u≠cycle i) (vOutside : ∀ i,v≠cycle i) (different : u≠v)
    (u0 : G.Adj u (cycle (cycleStep base 0))) (uh : G.Adj u (cycle (cycleStep base h)))
    (v1 : G.Adj v (cycle (cycleStep base 1))) (vk : G.Adj v (cycle (cycleStep base k))) :
    G.HasCycleAtLeast (L+1) := by
  let x := fun j => cycle (cycleStep base j)
  have gap : h<k := by rcases shift with one | two <;> omega
  have four : 4≤L := by omega
  have zero : cycleStep base 0=base := by
    apply Fin.ext
    change (base.val+0)%L=base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
  have turn : cycleStep (cycleStep base k) (L-k)=cycleStep base 0 := by
    rw [cycleStep_add,show k+(L-k)=L by omega,cycleStep_period,zero]
  let arc := (G.path_along_cycle cycle distinct rim (cycleStep base k)
    (l:=L-k) (by omega)).reframe rfl (congrArg cycle turn)
  have arcOutside (w : Fin N) (outside : ∀ i,w≠cycle i) : ∀ i,arc.vertex i≠w := by
    intro i
    exact Ne.symm (outside _)
  have arcAvoid (r : Nat) (positive : 1≤r) (before : r≤h) : ∀ i,arc.vertex i≠x r := by
    intro i equal
    have bound := i.isLt
    change cycle (cycleStep (cycleStep base k) i.val)=cycle (cycleStep base r) at equal
    have coordinates := distinct equal
    rw [cycleStep_add] at coordinates
    let position : Fin L := ⟨(k+i.val)%L,Nat.mod_lt _ (by omega)⟩
    let target : Fin L := ⟨r,by omega⟩
    have normal : cycleStep base position.val=cycleStep base (k+i.val) := by
      apply Fin.ext
      exact Nat.add_mod_mod _ _ _
    have indices := cycleRotation_injective base
      (show cycleStep base position.val=cycleStep base target.val from normal.trans coordinates)
    have values := congrArg (fun t : Fin L => t.val) indices
    change (k+i.val)%L=r at values
    by_cases last : k+i.val=L
    · rw [last,Nat.mod_self] at values;omega
    · rw [Nat.mod_eq_of_lt (show k+i.val<L by omega)] at values;omega
  have arcU := arcOutside u uOutside
  let first := arc.snoc u arcU (G.symmetric u0)
  have hFresh : ∀ i,first.vertex i≠x h := snoc_avoids arc u arcU (G.symmetric u0)
    (x h) (arcAvoid h (by omega) (by omega)) (uOutside _)
  let left := first.snoc (x h) hFresh uh
  have middleEnd : cycleStep (cycleStep base 1) (h-1)=cycleStep base h := by
    rw [cycleStep_add,show 1+(h-1)=h by omega]
  let middle := ((G.path_along_cycle cycle distinct rim (cycleStep base 1)
    (l:=h-1) (by omega)).reframe rfl (congrArg cycle middleEnd)).reverse
  have middleSupport : ∀ j,∃ r : Nat,1≤r ∧ r≤h ∧ middle.vertex j=x r := by
    intro j
    have bound := j.rev.isLt
    refine ⟨1+j.rev.val,by omega,by omega,?_⟩
    change cycle (cycleStep (cycleStep base 1) j.rev.val)=cycle (cycleStep base (1+j.rev.val))
    rw [cycleStep_add]
  have meeting : ∀ i j,left.vertex i=middle.vertex j → left.vertex i=x h := by
    intro i j equal
    induction i using Fin.lastCases with
    | last => simp only [left,Graph.SimplePath.snoc,Fin.lastCases_last]
    | cast i =>
      simp only [left,Graph.SimplePath.snoc,Fin.lastCases_castSucc] at equal ⊢
      induction i using Fin.lastCases with
      | last =>
        simp only [first,Graph.SimplePath.snoc,Fin.lastCases_last] at equal
        obtain ⟨r,_,_,support⟩ := middleSupport j
        exact False.elim (uOutside _ (equal.trans support))
      | cast i =>
        simp only [first,Graph.SimplePath.snoc,Fin.lastCases_castSucc] at equal
        obtain ⟨r,positive,before,support⟩ := middleSupport j
        exact False.elim (arcAvoid r positive before i (equal.trans support))
  let joined := left.join middle meeting
  have firstAvoidV : ∀ i,first.vertex i≠v := snoc_avoids arc u arcU (G.symmetric u0) v
    (arcOutside v vOutside) different
  have leftAvoidV : ∀ i,left.vertex i≠v := snoc_avoids first (x h) hFresh uh v firstAvoidV
    (Ne.symm (vOutside _))
  have middleAvoidV : ∀ j,middle.vertex j≠v := by
    intro j
    obtain ⟨r,_,_,support⟩ := middleSupport j
    rw [support]
    exact Ne.symm (vOutside _)
  have freshV : ∀ i,joined.vertex i≠v := by
    intro i
    change (if low : i.val<L-k+1+1 then left.vertex ⟨i.val,by omega⟩
      else middle.vertex ⟨i.val-(L-k+1+1),by have := i.isLt;omega⟩)≠v
    split
    · exact leftAvoidV _
    · exact middleAvoidV _
  let full := joined.snoc v freshV (G.symmetric v1)
  refine ⟨L-k+1+1+(h-1)+1+1,?_,full.vertex,full.injective,G.cycle_embedding_of_closed_path full vk⟩
  rcases shift with one | two <;> omega

#check long_cycle_from_shifted_contacts
end Erdos556External.ShiftedExteriorDetour
