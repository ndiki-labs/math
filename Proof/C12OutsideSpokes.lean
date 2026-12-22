module
import all C12OutsidePacking
import all C12RostaRed

/-! Christian Hissibini, private. Outside vertices adjacent in the
physical graph cannot attach across one or two successive rim edges
when the rim is a longest cycle. -/
namespace Erdos556External.C12OutsideSpokes

open RamseyC12 C12RostaFrame C12RostaRed C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleStep_period)
set_option autoImplicit false

private theorem around {k : Nat} (a : Fin k) {gap : Nat} (h : gap≤k) :
    cycleStep (cycleStep a gap) (k-gap)=a := by
  rw [cycleStep_add,show gap+(k-gap)=k by omega,cycleStep_period]

theorem forbids_one {n k : Nat} (G : Graph n) (r : Rim G k) (three : 3≤k)
    (longest : ¬(relation G).HasCycleAtLeast (k+1)) (x : Fin n) (fresh : outside r x)
    (a : Fin k) (first : a∈touches r x) (next : Erdos556.next a∈touches r x) : False := by
  let H := relation G
  let b := cycleStep a 1
  have real (i : Fin k) : H.Adj (r.vertices i) (r.vertices (cycleStep i 1)) := r.follows _ _ rfl
  let p := H.path_along_cycle (l:=k-1) r.vertices r.vertices.injective real b (by omega)
  have closes : H.Adj (r.vertices (cycleStep b (k-1))) x := by
    rw [around a (by omega : 1≤k)]
    exact (touches_iff r x a).mp first
  let q := p.snoc x (fun i=>fresh _) closes
  have wrap : H.Adj x (r.vertices b) := H.symmetric ((touches_iff r x _).mp next)
  exact longest ⟨k-1+1+1,by omega,q.vertex,q.injective,H.cycle_embedding_of_closed_path q wrap⟩

theorem forbids_pair {n k : Nat} (G : Graph n) (r : Rim G k) (three : 3≤k)
    (longest : ¬(relation G).HasCycleAtLeast (k+1)) (x y : Fin n)
    (freshX : outside r x) (freshY : outside r y) (different : x≠y) (bridge : G.adj x y=true)
    (a : Fin k) (gap : Nat) (positive : 1≤gap) (short : gap≤2)
    (first : a∈touches r x) (later : cycleStep a gap∈touches r y) : False := by
  let H := relation G
  let b := cycleStep a gap
  have real (i : Fin k) : H.Adj (r.vertices i) (r.vertices (cycleStep i 1)) := r.follows _ _ rfl
  let p := H.path_along_cycle (l:=k-gap) r.vertices r.vertices.injective real b (by omega)
  have endEdge : H.Adj (r.vertices (cycleStep b (k-gap))) x := by
    rw [around a (by omega : gap≤k)]
    exact (touches_iff r x a).mp first
  let prefixPath := p.snoc x (fun _=>freshX _) endEdge
  have absent (i : Fin ((k-gap)+1+1)) : prefixPath.vertex i≠y := by
    induction i using Fin.lastCases with
    | last =>
      rw [prefixPath.last]
      exact different
    | cast j =>
      have actual : p.vertex j≠y := freshY _
      simpa [prefixPath,RamseyC9.Graph.SimplePath.snoc] using actual
  let q := prefixPath.snoc y absent bridge
  have wrap : H.Adj y (r.vertices b) := H.symmetric ((touches_iff r y _).mp later)
  exact longest ⟨k-gap+1+1+1,by omega,q.vertex,q.injective,H.cycle_embedding_of_closed_path q wrap⟩

theorem single_degree {n k : Nat} (G : Graph n) (r : Rim G k) (three : 3≤k)
    (longest : ¬(relation G).HasCycleAtLeast (k+1)) (x : Fin n) (fresh : outside r x) :
    (touches r x).card ≤ k/2 := by
  have bound := C12OutsidePacking.single (touches r x)
    (fun i hi hc=>forbids_one G r three longest x fresh i hi hc)
  omega

theorem pair_degree {n k : Nat} (G : Graph n) (r : Rim G k) (three : 3≤k)
    (longest : ¬(relation G).HasCycleAtLeast (k+1)) (x y : Fin n)
    (freshX : outside r x) (freshY : outside r y) (different : x≠y) (bridge : G.adj x y=true) :
    (touches r x).card+(touches r y).card ≤ 2*k/3 := by
  have rev : G.adj y x=true := (G.symm _ _).trans bridge
  have apart (i : Fin k) (hi : i∈touches r x∪touches r y)
      (hj : Erdos556.next i∈touches r x∪touches r y) : False := by
    rcases Finset.mem_union.mp hi with xin | yin <;> rcases Finset.mem_union.mp hj with xnext | ynext
    · exact forbids_one G r three longest x freshX i xin xnext
    · exact forbids_pair G r three longest x y freshX freshY different bridge i 1 (by omega) (by omega) xin ynext
    · exact forbids_pair G r three longest y x freshY freshX (Ne.symm different) rev i 1 (by omega) (by omega) yin xnext
    exact forbids_one G r three longest y freshY i yin ynext
  have farther (i : Fin k) (hi : i∈touches r x∩touches r y)
      (hj : Erdos556.next (Erdos556.next i)∈touches r x∪touches r y) : False := by
    obtain ⟨xin,yin⟩ := Finset.mem_inter.mp hi
    have shift : cycleStep i 2=Erdos556.next (Erdos556.next i) := (cycleStep_add i 1 1).symm
    rcases Finset.mem_union.mp hj with xnext | ynext
    · exact forbids_pair G r three longest y x freshY freshX (Ne.symm different) rev i 2 (by omega) (by omega) yin
        (shift.symm ▸ xnext)
    exact forbids_pair G r three longest x y freshX freshY different bridge i 2 (by omega) (by omega) xin
      (shift.symm ▸ ynext)
  have packed := C12OutsidePacking.combined (touches r x) (touches r y) apart farther
  omega

#print axioms single_degree
#print axioms pair_degree

end Erdos556External.C12OutsideSpokes
