module
import all C12OutsideSpokes

/-! Christian Hissibini, private. Exact rim splices using one outside
vertex or one genuine outside edge. -/
namespace Erdos556External.C12RimSplice

open RamseyC12 C12RostaFrame C12RostaRed C12ShortCircumference ExteriorBlockReduction
open RamseyC9 (cycleStep cycleStep_add cycleStep_period)
set_option autoImplicit false

theorem exact_iff {n k : Nat} (G : Graph n) :
    ContainsExact (relation G) k ↔ G.ContainsCycle k := by
  constructor
  · rintro ⟨f,once,edges⟩
    refine ⟨f,once,?_⟩
    intro i j after
    have eq : Erdos556.next i=j := Fin.ext after.symm
    rw [←eq]
    exact edges i
  rintro ⟨f,once,edges⟩
  exact ⟨f,once,fun i=>edges _ _ rfl⟩

theorem exactRim {n k : Nat} (G : Graph n) (r : Rim G k) : G.ContainsCycle k :=
  ⟨r.vertices,r.vertices.injective,r.follows⟩

theorem addOne {n k d : Nat} (G : Graph n) (r : Rim G k) (fits : d<k)
    (x : Fin n) (fresh : outside r x) (a : Fin k) (first : a∈touches r x)
    (last : cycleStep a d∈touches r x) : G.ContainsCycle (d+2) := by
  let H := relation G
  have real (i : Fin k) : H.Adj (r.vertices i) (r.vertices (cycleStep i 1)) := r.follows _ _ rfl
  let p := H.path_along_cycle (l:=d) r.vertices r.vertices.injective real a fits
  let q := p.snoc x (fun _=>fresh _) ((touches_iff r x _).mp last)
  have wrap : H.Adj x (r.vertices a) := H.symmetric ((touches_iff r x a).mp first)
  exact (exact_iff G).mp ⟨q.vertex,q.injective,H.cycle_embedding_of_closed_path q wrap⟩

theorem addTwo {n k d : Nat} (G : Graph n) (r : Rim G k) (fits : d<k)
    (x y : Fin n) (freshX : outside r x) (freshY : outside r y)
    (different : x≠y) (link : G.adj x y=true) (a : Fin k)
    (first : a∈touches r y) (last : cycleStep a d∈touches r x) :
    G.ContainsCycle (d+3) := by
  let H := relation G
  have real (i : Fin k) : H.Adj (r.vertices i) (r.vertices (cycleStep i 1)) := r.follows _ _ rfl
  let p := H.path_along_cycle (l:=d) r.vertices r.vertices.injective real a fits
  let q := p.snoc x (fun _=>freshX _) ((touches_iff r x _).mp last)
  have noRepeat (i : Fin (d+2)) : q.vertex i≠y := by
    induction i using Fin.lastCases with
    | last =>
      rw [q.last]
      exact different
    | cast i =>
      have old : p.vertex i≠y := freshY _
      simpa [q,RamseyC9.Graph.SimplePath.snoc] using old
  let z := q.snoc y noRepeat link
  have wrap : H.Adj y (r.vertices a) := H.symmetric ((touches_iff r y a).mp first)
  exact (exact_iff G).mp ⟨z.vertex,z.injective,H.cycle_embedding_of_closed_path z wrap⟩

theorem noOneShift {n k d : Nat} (G : Graph n) (r : Rim G k) (fits : d<k)
    (x : Fin n) (fresh : outside r x) (avoid : ¬G.ContainsCycle (d+2))
    (a : Fin k) (first : a∈touches r x) : cycleStep a d∉touches r x :=
  fun last=>avoid (addOne G r fits x fresh a first last)

theorem noTwoShift {n k d : Nat} (G : Graph n) (r : Rim G k) (fits : d<k)
    (x y : Fin n) (freshX : outside r x) (freshY : outside r y)
    (different : x≠y) (link : G.adj x y=true) (avoid : ¬G.ContainsCycle (d+3))
    (a : Fin k) (first : a∈touches r x) : cycleStep a d∉touches r y :=
  fun last=>avoid (addTwo G r fits y x freshY freshX (Ne.symm different)
    ((G.symm _ _).trans link) a first last)

theorem shift_reverse {k d : Nat} (a b : Fin k) (fit : d≤k) (eq : b=cycleStep a d) :
    a=cycleStep b (k-d) := by
  rw [eq,cycleStep_add,show d+(k-d)=k by omega,cycleStep_period]

#print axioms addOne
#print axioms addTwo

end Erdos556External.C12RimSplice
