module
import all Erdos556External.BipartiteJacksonConsumer
import all Erdos556External.LayerRoutes
import all Erdos556External.BicycleCyclePair

/-! Christian Hissibini. Actual cycle augmentations for the short
Jackson proof. Every newly introduced vertex is fresh in the real graph. -/
namespace Erdos556External.BipartiteJacksonCycleEdits

open Erdos556 RamseyC9 SimpleGraph Erdos556.OddWindows LayerRoutes
open BipartiteJacksonConsumer (HasCycle)
open Erdos556External.ActualOddBase (labelled)
set_option autoImplicit false
universe u

private def arcPool {V : Type u} {n : Nat} (C : Fin n → V) (start : Fin n) (length : Nat) :
    List V := List.ofFn fun i : Fin (length+1) => C (cycleStep start i.val)

private theorem arc_fresh {V : Type u} {n : Nat} {C : Fin n → V} {v : V}
    (fresh : ∀ j,C j≠v) (start : Fin n) (q : Nat) : v∉arcPool C start q := by
  intro member
  obtain ⟨i,same⟩ := List.mem_ofFn.1 member
  exact fresh (cycleStep start i.val) same

private noncomputable def arc {V : Type u} [Fintype V] (G : SimpleGraph V) {n q : Nat}
    (C : Fin n → V) (once : Function.Injective C)
    (rim : ∀ i,G.Adj (C i) (C (Erdos556.next i))) (start : Fin n) (short : q<n) :
    Route G.Adj (arcPool C start q) q (C start) (C (cycleStep start q)) := by
  let f := Fintype.equivFin V
  let H := labelled G
  let seq := f ∘ C
  have edges (i : Fin n) : H.Adj (seq i) (seq (cycleStep i 1)) := by
    change G.Adj (f.symm (f (C i))) (f.symm (f (C (Erdos556.next i))))
    simpa only [Equiv.symm_apply_apply] using rim i
  let R := H.path_along_cycle seq (f.injective.comp once) edges start (l := q) short
  let P : Path G.Adj (q+1) :=
    ⟨fun i => C (cycleStep start i.val),
      fun _ _ same => R.injective (congrArg f same),
      fun i => by
        have consecutive := R.consecutive ⟨i.val,by have := i.isLt;omega⟩
        change G.Adj (f.symm (f (C (cycleStep start i.val))))
          (f.symm (f (C (cycleStep start (i.val+1))))) at consecutive
        simpa only [Equiv.symm_apply_apply] using consecutive⟩
  have zero : cycleStep start 0=start := by
    apply Fin.ext
    simp [cycleStep,Nat.mod_eq_of_lt start.isLt]
  exact ⟨P,congrArg C zero,rfl,fun i => List.mem_ofFn.2 ⟨i,rfl⟩⟩

private def reverseRoute {V : Type u} {G : SimpleGraph V} {pool : List V} {q : Nat} {x y : V}
    (R : Route G.Adj pool q x y) : Route G.Adj pool q y x where
  path :=
    { vertex := fun i => R.path.vertex ⟨q-i.val,by omega⟩
      injective := by
        intro i j same
        have equal := congrArg Fin.val (R.path.injective same)
        change q-i.val=q-j.val at equal
        have hi := i.isLt
        have hj := j.isLt
        exact Fin.ext (by omega)
      step := by
        intro i
        have hi := i.isLt
        have rev := (R.path.step ⟨q-(i.val+1),by omega⟩).symm
        have previous : q-(i.val+1)+1=q-i.val := by omega
        simpa only [previous] using rev }
  starts := by simpa using R.ends
  ends := by simpa using R.starts
  inside := fun _ => R.inside _

private theorem close_arc {V : Type u} [Fintype V] (G : SimpleGraph V)
    {pool : List V} {q : Nat} {x y : V} (P : Route G.Adj pool q x y) (close : G.Adj y x) :
    HasCycle G (q+1) := by
  let f := Fintype.equivFin V
  let H := labelled G
  let R := BicycleCyclePair.labelledPath G P.path
  have edge : H.Adj (f (P.path.vertex ⟨q,by omega⟩)) (f (P.path.vertex ⟨0,by omega⟩)) := by
    change G.Adj (f.symm (f (P.path.vertex ⟨q,by omega⟩)))
      (f.symm (f (P.path.vertex ⟨0,by omega⟩)))
    simpa only [Equiv.symm_apply_apply,P.starts,P.ends] using close
  have cycle := H.cycle_embedding_of_closed_path R edge
  refine ⟨P.path.vertex,P.path.injective,?_⟩
  intro i
  have step := cycle i
  change G.Adj (f.symm (f (P.path.vertex i))) (f.symm (f (P.path.vertex (Erdos556.next i)))) at step
  simpa only [Equiv.symm_apply_apply] using step

private theorem close_two_arcs {V : Type u} [Fintype V] (G : SimpleGraph V)
    {left right : List V} {p q : Nat} {x y : V}
    (P : Route G.Adj left p x y) (Q : Route G.Adj right q y x) (pPos : 0<p) (qPos : 0<q)
    (separate : ∀ v,v∈left → v∈right → v=x ∨ v=y) :
    HasCycle G (p+q) := by
  let f := Fintype.equivFin V
  let H := labelled G
  let A : H.SimplePath p (f x) (f y) :=
    (BicycleCyclePair.labelledPath G P.path).reframe (congrArg f P.starts) (congrArg f P.ends)
  let B : H.SimplePath q (f y) (f x) :=
    (BicycleCyclePair.labelledPath G Q.path).reframe (congrArg f Q.starts) (congrArg f Q.ends)
  have cycle : H.HasCycleLength (p+q) := by
    apply H.cycle_of_two_paths A B pPos qPos
    intro i j beforeI beforeJ collide
    have same : P.path.vertex i=Q.path.vertex j := f.injective collide
    have support := separate (P.path.vertex i) (P.inside i) (same.symm ▸ Q.inside j)
    rcases support with xEnd|yEnd
    · have endpoint : B.vertex j=f x := congrArg f (same.symm.trans xEnd)
      have val := congrArg Fin.val (B.injective (endpoint.trans B.last.symm))
      change j.val=q at val
      omega
    · have endpoint : A.vertex i=f y := congrArg f yEnd
      have val := congrArg Fin.val (A.injective (endpoint.trans A.last.symm))
      change i.val=p at val
      omega
  obtain ⟨order,unique,edges⟩ := cycle
  exact ⟨f.symm ∘ order,f.symm.injective.comp unique,edges⟩

/-- Replace one old edge by a three-edge detour. -/
theorem extend_edge {V : Type u} [Fintype V] (G : SimpleGraph V) {n : Nat} (nonzero : 0<n)
    (C : Fin n → V) (once : Function.Injective C)
    (rim : ∀ i,G.Adj (C i) (C (Erdos556.next i))) (i : Fin n) {x y : V}
    (freshX : ∀ j,C j≠x) (freshY : ∀ j,C j≠y) (different : x≠y)
    (first : G.Adj (C i) x) (middle : G.Adj x y) (last : G.Adj y (C (Erdos556.next i))) :
    HasCycle G (n+2) := by
  let start := Erdos556.next i
  have endpoint : cycleStep start (n-1)=i := by
    apply Fin.ext
    have bound := i.isLt
    change (((i.val+1)%n)+(n-1))%n=i.val
    by_cases wrap : i.val+1=n
    · rw [wrap,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (show i.val+1<n by omega),show i.val+1+(n-1)=i.val+n by omega]
      simpa [Nat.add_mod,Nat.mod_eq_of_lt bound]
  let old : Route G.Adj (arcPool C start (n-1)) (n-1) (C start) (C i) :=
    endpoint ▸ arc G C once rim start (by omega)
  let withX := old.append x (arc_fresh freshX start (n-1)) first
  have notY : y∉x::arcPool C start (n-1) :=
    fun h => (List.mem_cons.1 h).elim (fun same => different same.symm) (arc_fresh freshY start (n-1))
  let finished := withX.append y notY middle
  have done := close_arc G finished last
  exact (show n-1+1+1+1=n+2 by omega) ▸ done

/-- Keep all but the middle vertex of a two-edge cycle arc, and
replace it by three new vertices. The retained arc begins at index 3. -/
theorem extend_past_one {V : Type u} [Fintype V] (G : SimpleGraph V) {n : Nat} (four : 4≤n)
    (C : Fin n → V) (once : Function.Injective C)
    (rim : ∀ i,G.Adj (C i) (C (Erdos556.next i))) {x y z : V}
    (freshX : ∀ j,C j≠x) (freshY : ∀ j,C j≠y) (freshZ : ∀ j,C j≠z)
    (xy : x≠y) (yz : y≠z) (xz : x≠z)
    (first : G.Adj (C ⟨1,by omega⟩) x) (middle : G.Adj x y)
    (next : G.Adj y z) (last : G.Adj z (C ⟨3,by omega⟩)) : HasCycle G (n+2) := by
  let start : Fin n := ⟨3,by omega⟩
  have endpoint : cycleStep start (n-2)=⟨1,by omega⟩ := by
    apply Fin.ext
    change (3+(n-2))%n=1
    rw [show 3+(n-2)=1+n by omega]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<n)]
  let old : Route G.Adj (arcPool C start (n-2)) (n-2) (C start) (C ⟨1,by omega⟩) :=
    endpoint ▸ arc G C once rim start (by omega)
  let withX := old.append x (arc_fresh freshX start (n-2)) first
  have notY : y∉x::arcPool C start (n-2) := by
    simp only [List.mem_cons,not_or]
    exact ⟨Ne.symm xy,arc_fresh freshY start (n-2)⟩
  let withY := withX.append y notY middle
  have notZ : z∉y::x::arcPool C start (n-2) := by
    simp only [List.mem_cons,not_or]
    exact ⟨Ne.symm yz,Ne.symm xz,arc_fresh freshZ start (n-2)⟩
  let finished := withY.append z notZ next
  have done := close_arc G finished last
  exact (show n-2+1+1+1+1=n+2 by omega) ▸ done

/-- Two replacements through distinct fresh vertices reconnect the
two old arcs after removing the edges at indices 0 and j. -/
theorem extend_two_edges {V : Type u} [Fintype V] (G : SimpleGraph V) {n : Nat}
    (C : Fin n → V) (once : Function.Injective C) (rim : ∀ i,G.Adj (C i) (C (Erdos556.next i)))
    (j : Nat) (jPos : 0<j) (room : j+1<n) {x y : V}
    (freshX : ∀ t,C t≠x) (freshY : ∀ t,C t≠y) (different : x≠y)
    (xZero : G.Adj x (C ⟨0,by omega⟩)) (xJ : G.Adj x (C ⟨j,by omega⟩))
    (yOne : G.Adj y (C ⟨1,by omega⟩)) (yJ : G.Adj y (C ⟨j+1,room⟩)) :
    HasCycle G (n+2) := by
  let a : Fin n := ⟨1,by omega⟩
  let b : Fin n := ⟨j+1,room⟩
  have lastA : cycleStep a (j-1)=⟨j,by omega⟩ := by
    apply Fin.ext
    change (1+(j-1))%n=j
    rw [show 1+(j-1)=j by omega,Nat.mod_eq_of_lt (by omega)]
  have lastB : cycleStep b (n-(j+1))=⟨0,by omega⟩ := by
    apply Fin.ext
    change (j+1+(n-(j+1)))%n=0
    rw [show j+1+(n-(j+1))=n by omega,Nat.mod_self]
  let A : Route G.Adj (arcPool C a (j-1)) (j-1) (C a) (C ⟨j,by omega⟩) :=
    lastA ▸ arc G C once rim a (by omega)
  let B : Route G.Adj (arcPool C b (n-(j+1))) (n-(j+1)) (C b) (C ⟨0,by omega⟩) :=
    lastB ▸ arc G C once rim b (by omega)
  obtain ⟨P⟩ := attach_two_ends (reverseRoute A) x y
    (arc_fresh freshX a _) (arc_fresh freshY a _) different xJ yOne.symm
  obtain ⟨Q⟩ := attach_two_ends B y x
    (arc_fresh freshY b _) (arc_fresh freshX b _) (Ne.symm different) yJ xZero.symm
  have disjoint (v : V) (onA : v∈arcPool C a (j-1)) (onB : v∈arcPool C b (n-(j+1))) : False := by
    obtain ⟨s,one⟩ := List.mem_ofFn.1 onA
    obtain ⟨t,two⟩ := List.mem_ofFn.1 onB
    have equal := congrArg Fin.val (once (one.trans two.symm))
    have sBound := s.isLt
    have tBound := t.isLt
    change (1+s.val)%n=(j+1+t.val)%n at equal
    rw [Nat.mod_eq_of_lt (show 1+s.val<n by omega)] at equal
    by_cases wraps : j+1+t.val=n
    · rw [wraps,Nat.mod_self] at equal
      omega
    · rw [Nat.mod_eq_of_lt (show j+1+t.val<n by omega)] at equal
      omega
  have noOverlap (v : V) (onA : v∈x::y::arcPool C a (j-1))
      (onB : v∈y::x::arcPool C b (n-(j+1))) : v=x ∨ v=y := by
    simp only [List.mem_cons] at onA onB
    rcases onA with l|l|l
    · exact Or.inl l
    · exact Or.inr l
    rcases onB with r|r|r
    · exact Or.inr r
    · exact Or.inl r
    exact False.elim (disjoint v l r)
  have result := close_two_arcs G P Q (by omega) (by omega) noOverlap
  exact (show (j-1+2)+(n-(j+1)+2)=n+2 by omega) ▸ result

#check extend_edge
#print axioms extend_edge
#check extend_past_one
#print axioms extend_past_one
#check extend_two_edges
#print axioms extend_two_edges

end Erdos556External.BipartiteJacksonCycleEdits
