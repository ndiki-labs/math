module
import all Erdos556.IncidenceBands
import all Erdos556.TriangleFreeBound

/-! Private #556, Christian Hissibini.
Source r85, threshold798: triangle-free cap152 and stronger internal
codegrees across a codegree305 separation. These discharge structural
sublemmas of recruitment, not the full LowFamilyCap or a Ramsey interval.
Every degree and common-neighbour count stays on the same full real cut.
-/
namespace Erdos556.LowBandStructure798

open IncidenceCodegrees IncidenceBands CommonNeighbourPools ReserveWindow798
open TriangleFreeBound

def Strong {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (threshold : Nat) (u v : Fin N) : Prop :=
  u ≠ v ∧ threshold ≤ (common vertices colour c u v).length

theorem common_symm {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (u v : Fin N) :
    (common vertices colour c u v).length=(common vertices colour c v u).length :=
  StrongPathCover.codegree_symm vertices (fun u x => decide (colour u x=c)) u v

theorem strong_triangle {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : witnesses.Nodup) (many : 153 ≤ witnesses.length)
    (band : ∀ u ∈ witnesses, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    ∃ u ∈ witnesses, ∃ v ∈ witnesses, ∃ w ∈ witnesses,
      u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      m+1 ≤ (common vertices colour c u v).length ∧
      m+1 ≤ (common vertices colour c v w).length ∧
      m+1 ≤ (common vertices colour c w u).length := by
  classical
  let edge := fun u v => u ∈ witnesses ∧ v ∈ witnesses ∧ Strong vertices colour c (m+1) u v
  have symmetric : ∀ {u v}, edge u v → edge v u := by
    intro u v h
    exact ⟨h.2.1, h.1, h.2.2.1.symm, by simpa [common_symm vertices colour c v u] using h.2.2.2⟩
  have bounds := band_independence_798 m lower upper vertices witnesses colour c band cutOrder
  have independence : IndependenceBound edge witnesses 16 := by
    intro xs subset xsDistinct independent
    apply bounds.1 xs subset xsDistinct
    intro u hu v hv different adjacent
    exact independent u hu v hv different ⟨subset hu, subset hv, different, adjacent⟩
  apply Classical.byContradiction
  intro absent
  have free : TriangleFree edge := by
    intro u v w uv vw wu
    exact absent ⟨u, uv.1, v, uv.2.1, w, vw.2.1,
      uv.2.2.1, vw.2.2.1, wu.2.2.1, uv.2.2.2, vw.2.2.2, wu.2.2.2⟩
  have small := triangle_free_152 edge symmetric free witnesses distinct independence
  omega

theorem triple_codegree_bound {A : Type u} {V : Type v}
    (vertices : List A) (adj : V → A → Bool) (m : Nat)
    (u v w : V)
    (du : 1000*vertices.length ≤ 2000*degree vertices adj u+740*m)
    (dv : 1000*vertices.length ≤ 2000*degree vertices adj v+740*m)
    (dw : 1000*vertices.length ≤ 2000*degree vertices adj w+740*m) :
    1000*vertices.length ≤ 2000*(codegree vertices adj u v+
      codegree vertices adj u w+codegree vertices adj v w)+2220*m := by
  have band : ∀ x ∈ [u,v,w], 1000*vertices.length ≤ 2000*degree vertices adj x+740*m := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact du
    · exact dv
    · exact dw
  have total := band_sum vertices adj [u,v,w] m band
  have lower := aggregate_from_linear vertices adj [u,v,w] 1 1 (fun j hj => by
    have h := linear_3 j (by simpa using hj)
    simpa using h)
  rw [← row_sum_swap] at lower
  simp only [pairs, cross, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, Nat.add_zero] at total lower
  omega

def internalMarginB (m : Nat) : Bool := decide
  (4220*m+1234000 < 1000*(2*(minimumOrder m+134)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem internal_margins_check : (List.range 525).all (fun i => internalMarginB (798+i))=true := by decide

theorem internal_margin_798 (m N : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (cutOrder : 2*(minimumOrder m+134) ≤ N) : 4220*m+1234000 < 1000*N := by
  have member : m-798 ∈ List.range 525 := List.mem_range.mpr (by omega)
  have checked := (List.all_eq_true.mp internal_margins_check) (m-798) member
  have valid : 4220*m+1234000 < 1000*(2*(minimumOrder m+134)) := by
    have h := of_decide_eq_true checked
    simpa [internalMarginB, show 798+(m-798)=m by omega] using h
  omega

/-- Two small cross-codegrees to an actual opposite witness force a much
larger internal codegree. This statement concerns one colour at a time;
application in a second colour requires its own three band hypotheses.
-/
theorem internal_codegree_798 {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3) (u v w : Fin N)
    (du : 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+740*m)
    (dv : 1000*vertices.length ≤ 2000*(neighbours vertices colour c v).length+740*m)
    (dw : 1000*vertices.length ≤ 2000*(neighbours vertices colour c w).length+740*m)
    (uw : (common vertices colour c u w).length ≤ 305)
    (vw : (common vertices colour c v w).length ≤ 305)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    m+8 ≤ (common vertices colour c u v).length := by
  have margin := internal_margin_798 m vertices.length lower upper cutOrder
  have bound := triple_codegree_bound vertices (fun u x => decide (colour u x=c)) m u v w du dv dw
  change 1000*vertices.length ≤ 2000*((common vertices colour c u v).length+
    (common vertices colour c u w).length+(common vertices colour c v w).length)+2220*m at bound
  omega

end Erdos556.LowBandStructure798
