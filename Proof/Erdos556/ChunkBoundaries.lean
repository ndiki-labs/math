module
import all Erdos556.MinimalPathCover
import all Erdos556.SevenPivotOrder

/-! Private #556, Christian Hissibini.
Boundary indices of nonempty disjoint path chunks. Each chunk contributes
exactly one possible weak cyclic step (including the closing step). All
other steps are proved retained strong steps, rather than counted as edges
of an unverified graph enumeration.
-/
namespace Erdos556.ChunkBoundaries

open Erdos556Splices

def boundaryAt : (chunks : List (List V)) → Fin chunks.length → Nat
  | [], i => Fin.elim0 i
  | p::ps, i => Fin.cases (p.length-1) (fun j => p.length+boundaryAt ps j) i

theorem boundary_lt (chunks : List (List V))
    (nonempty : ∀ p ∈ chunks, p ≠ []) (i : Fin chunks.length) :
    boundaryAt chunks i < chunks.flatten.length := by
  induction chunks with
  | nil => exact Fin.elim0 i
  | cons p ps ih =>
    have positive : 0 < p.length := List.length_pos_iff.mpr (nonempty p (by simp))
    have tail := ih (fun q hq => nonempty q (List.mem_cons_of_mem p hq))
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [boundaryAt, Fin.cases_zero, List.flatten_cons, List.length_append]
      omega
    · have h := tail j
      simpa [boundaryAt] using Nat.add_lt_add_left h p.length

theorem boundary_injective (chunks : List (List V))
    (nonempty : ∀ p ∈ chunks, p ≠ []) : Function.Injective (boundaryAt chunks) := by
  induction chunks with
  | nil => intro i; exact Fin.elim0 i
  | cons p ps ih =>
    have positive : 0 < p.length := List.length_pos_iff.mpr (nonempty p (by simp))
    have tailNE := fun q hq => nonempty q (List.mem_cons_of_mem p hq)
    have tail := ih tailNE
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro; rfl
      · intro equal
        simp only [boundaryAt, Fin.cases_zero, Fin.cases_succ] at equal
        omega
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro equal
        simp only [boundaryAt, Fin.cases_zero, Fin.cases_succ] at equal
        omega
      · intro equal
        simp only [boundaryAt, Fin.cases_succ] at equal
        exact congrArg Fin.succ (tail (Nat.add_left_cancel equal))

theorem last_boundary (chunks : List (List V)) (positive : 0 < chunks.length)
    (nonempty : ∀ p ∈ chunks, p ≠ []) :
    boundaryAt chunks ⟨chunks.length-1, by omega⟩=chunks.flatten.length-1 := by
  induction chunks with
  | nil => simp at positive
  | cons p ps ih =>
    have pPositive : 0 < p.length := List.length_pos_iff.mpr (nonempty p (by simp))
    cases ps with
    | nil => simp [boundaryAt]
    | cons q qs =>
      have tailNE := fun r hr => nonempty r (List.mem_cons_of_mem p hr)
      have tail := ih (by simp) tailNE
      have qPositive : 0 < q.length := List.length_pos_iff.mpr (tailNE q (by simp))
      have indexEq : (⟨(p::q::qs).length-1, by simp⟩ : Fin (p::q::qs).length)=
          (⟨(q::qs).length-1, by simp⟩ : Fin (q::qs).length).succ := by
        apply Fin.ext
        simp
      rw [indexEq]
      change p.length+boundaryAt (q::qs) ⟨(q::qs).length-1, by simp⟩=
        (p::q::qs).flatten.length-1
      rw [tail]
      simp only [List.flatten_cons, List.length_append] at *
      omega

theorem nonboundary_step {V : Type u} {edge : V → V → Prop}
    (chunks : List (List V)) (nonempty : ∀ p ∈ chunks, p ≠ [])
    (chains : ∀ p ∈ chunks, Chain edge p) (i : Nat) (room : i+1 < chunks.flatten.length)
    (notBoundary : ∀ j, boundaryAt chunks j ≠ i) :
    edge (chunks.flatten[i]'(by omega)) (chunks.flatten[i+1]'room) := by
  induction chunks generalizing i with
  | nil => simp at room
  | cons p ps ih =>
    have pPositive : 0 < p.length := List.length_pos_iff.mpr (nonempty p (by simp))
    by_cases inHead : i+1 < p.length
    · simpa only [List.flatten_cons,
        List.getElem_append_left (as := p) (bs := ps.flatten) (i := i) (by omega),
        List.getElem_append_left (as := p) (bs := ps.flatten) (i := i+1) inHead] using
          IndexedPaths.chain_step (chains p (by simp)) i inHead
    · have notLast : p.length-1 ≠ i := by
        simpa [boundaryAt] using notBoundary 0
      have afterHead : p.length ≤ i := by omega
      have tailRoom : i-p.length+1 < ps.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at room
        omega
      have tailAvoid : ∀ j, boundaryAt ps j ≠ i-p.length := by
        intro j equal
        have avoid := notBoundary j.succ
        simp only [boundaryAt, Fin.cases_succ] at avoid
        omega
      have step := ih (fun q hq => nonempty q (List.mem_cons_of_mem p hq))
        (fun q hq => chains q (List.mem_cons_of_mem p hq)) (i-p.length) tailRoom tailAvoid
      simp only [List.flatten_cons, List.getElem_append_right afterHead,
        List.getElem_append_right (show p.length ≤ i+1 by omega)]
      simpa [show i+1-p.length=i-p.length+1 by omega] using step

end Erdos556.ChunkBoundaries
