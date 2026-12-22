module
import all Erdos556.IncidenceBands
import all Erdos556.LowBandStructure798
import all Erdos556.SeparatedBand798
import all Erdos556External.TailJGeometry

/-! Private #556, Christian Hissibini. Development support for the full
J-return lot, not separately admitted/countable progress units.
r85 IMPAIRS-HALL-FAMILLES-DE-FORT-DEGRE.md, lines 8--51:
actual full-cut low band N/2-2m/5, 22-witness and three-witness
incidence counts, real codegrees across a 505 separation.
r85 IMPAIRS-HALL-FERMETURE-UNIFORME.md: actual strong path cover.
No LowFamilyCap, recruitment of high pivots, FLPS or master is asserted.
-/
namespace Erdos556External.TailJCodegrees
open Erdos556 IncidenceCodegrees IncidenceBands CommonNeighbourPools
open FiniteReserves BinomialCertificates
set_option autoImplicit false

theorem band_sum {A V : Type} (anchors : List A) (adj : V → A → Bool)
    (ws : List V) (m : Nat)
    (band : ∀ u∈ws,5*anchors.length≤10*degree anchors adj u+4*m) :
    5*ws.length*anchors.length≤10*(ws.map (degree anchors adj)).sum+4*ws.length*m := by
  induction ws with
  | nil => simp
  | cons u us ih =>
    have head := band u (by simp)
    have tail := ih (fun v hv => band v (List.mem_cons_of_mem u hv))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.add_mul,Nat.mul_add]
    omega

set_option maxRecDepth 4096 in
theorem linear_22 (j : Nat) (bound : j≤22) : 9*j≤chooseCount j 2+45 := by
  have checked : ∀ i : Fin 23,9*i.val≤chooseCount i.val 2+45 := by decide
  exact checked ⟨j,by omega⟩

theorem strong_pair_22 {A V : Type} (anchors : List A) (adj : V → A → Bool)
    (ws : List V) (m : Nat) (distinct : ws.Nodup) (size : ws.length=22)
    (band : ∀ u∈ws,5*anchors.length≤10*degree anchors adj u+4*m)
    (margin : 1551*m<270*anchors.length) :
    ∃ u∈ws,∃ v∈ws,u≠v ∧ m+1≤codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u∈ws,∀ v∈ws,u≠v → codegree anchors adj u v≤m := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨u,hu,v,hv,different,by omega⟩
  have upper := common_sum_upper anchors adj ws distinct m small
  have count : chooseCount 22 2=231 := by decide
  rw [size,count] at upper
  have total := band_sum anchors adj ws m band
  rw [size] at total
  have lower := aggregate_from_linear anchors adj ws 9 45 (fun j hj => linear_22 j (by omega))
  rw [← row_sum_swap] at lower
  omega

theorem pair_506_in_three {A V : Type} (anchors : List A) (adj : V → A → Bool)
    (ws : List V) (m : Nat) (distinct : ws.Nodup) (size : ws.length=3)
    (band : ∀ u∈ws,5*anchors.length≤10*degree anchors adj u+4*m)
    (margin : 12*m+15150<5*anchors.length) :
    ∃ u∈ws,∃ v∈ws,u≠v ∧ 506≤codegree anchors adj u v := by
  classical
  apply Classical.byContradiction
  intro absent
  have small : ∀ u∈ws,∀ v∈ws,u≠v → codegree anchors adj u v≤505 := by
    intro u hu v hv different
    apply Nat.le_of_not_lt
    intro large
    exact absent ⟨u,hu,v,hv,different,by omega⟩
  have upper := common_sum_upper anchors adj ws distinct 505 small
  have count : chooseCount 3 2=3 := by decide
  rw [size,count] at upper
  have total := band_sum anchors adj ws m band
  rw [size] at total
  have lower := aggregate_from_linear anchors adj ws 1 1 (fun j hj => by
    have h := linear_3 j (by omega)
    simpa using h)
  rw [← row_sum_swap] at lower
  omega

theorem triple_codegree_bound {A V : Type} (vertices : List A) (adj : V → A → Bool)
    (m : Nat) (u v w : V)
    (du : 5*vertices.length≤10*degree vertices adj u+4*m)
    (dv : 5*vertices.length≤10*degree vertices adj v+4*m)
    (dw : 5*vertices.length≤10*degree vertices adj w+4*m) :
    5*vertices.length≤10*(codegree vertices adj u v+codegree vertices adj u w+
      codegree vertices adj v w)+12*m := by
  have band : ∀ x∈[u,v,w],5*vertices.length≤10*degree vertices adj x+4*m := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact du
    · exact dv
    · exact dw
  have total := band_sum vertices adj [u,v,w] m band
  have lower := aggregate_from_linear vertices adj [u,v,w] 1 1 (fun j hj => by
    have h := linear_3 j (by simpa using hj)
    simpa using h)
  rw [← row_sum_swap] at lower
  simp only [pairs,cross,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,Nat.add_zero] at total lower
  omega

theorem margins {m n : Nat} (tail : 1499≤m) (fullCut : 2*TailJGeometry.sideLower m≤n) :
    1551*m<270*n ∧ 12*m+15150<5*n ∧ 22*m+10170<5*n ∧
      2080*(2*m-ReserveWindow798.witnessOrder m)<512*n := by
  unfold TailJGeometry.sideLower ReserveWindow798.witnessOrder at *
  omega

theorem internal_codegree {N m : Nat} (tail : 1499≤m)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3) (u v w : Fin N)
    (du : 5*vertices.length≤10*(neighbours vertices colour c u).length+4*m)
    (dv : 5*vertices.length≤10*(neighbours vertices colour c v).length+4*m)
    (dw : 5*vertices.length≤10*(neighbours vertices colour c w).length+4*m)
    (uw : (common vertices colour c u w).length≤505)
    (vw : (common vertices colour c v w).length≤505)
    (fullCut : 2*TailJGeometry.sideLower m≤vertices.length) :
    m+8≤(common vertices colour c u v).length := by
  have margin := (margins tail fullCut).2.2.1
  have bound := triple_codegree_bound vertices (fun u x => decide (colour u x=c)) m u v w du dv dw
  change 5*vertices.length≤10*((common vertices colour c u v).length+
    (common vertices colour c u w).length+(common vertices colour c v w).length)+12*m at bound
  omega

theorem opposite_codegree {N m : Nat} (tail : 1499≤m)
    (vertices : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3) (u v w : Fin N)
    (cutU : ∀ x∈vertices,colour u x=red ∨ colour u x=green)
    (cutV : ∀ x∈vertices,colour v x=red ∨ colour v x=green)
    (dw : 5*vertices.length≤10*(neighbours vertices colour green w).length+4*m)
    (uw : (common vertices colour green u w).length≤505)
    (vw : (common vertices colour green v w).length≤505)
    (fullCut : 2*TailJGeometry.sideLower m≤vertices.length) :
    m+8≤(common vertices colour red u v).length := by
  have bound := SeparatedBand798.opposite_common_count vertices colour red green u v w cutU cutV
  have margin := (margins tail fullCut).2.2.1
  omega

theorem strong_path_cover {N m : Nat} (tail : 1499≤m)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : witnesses.Nodup)
    (majority : ∀ u∈witnesses,vertices.length≤2*(neighbours vertices colour c u).length)
    (fullCut : 2*TailJGeometry.sideLower m≤vertices.length) :
    ∃ paths,MinimalPathCover.Cover
      (fun u v => u≠v ∧ 2*m-ReserveWindow798.witnessOrder m+1≤
        (common vertices colour c u v).length) witnesses paths ∧ paths.length≤64 := by
  exact StrongPathCover.strong_path_cover vertices (fun u x => decide (colour u x=c))
    witnesses distinct (2*m-ReserveWindow798.witnessOrder m) majority (margins tail fullCut).2.2.2

#print axioms Erdos556External.TailJCodegrees.strong_pair_22
#print axioms Erdos556External.TailJCodegrees.pair_506_in_three
#print axioms Erdos556External.TailJCodegrees.internal_codegree
#print axioms Erdos556External.TailJCodegrees.opposite_codegree
#print axioms Erdos556External.TailJCodegrees.strong_path_cover

theorem band_independence {N m : Nat} (tail : 1499≤m)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u∈witnesses,5*vertices.length≤10*(neighbours vertices colour c u).length+4*m)
    (fullCut : 2*TailJGeometry.sideLower m≤vertices.length) :
    (∀ xs : List (Fin N),xs ⊆ witnesses → xs.Nodup →
      (∀ u∈xs,∀ v∈xs,u≠v → ¬(m+1≤(common vertices colour c u v).length)) → xs.length≤21) ∧
    (∀ xs : List (Fin N),xs ⊆ witnesses → xs.Nodup →
      (∀ u∈xs,∀ v∈xs,u≠v → ¬(506≤(common vertices colour c u v).length)) → xs.length≤2) := by
  have bounds := margins tail fullCut
  let adj := fun u x => decide (colour u x=c)
  constructor
  · apply independence_of_local_pairs (fun u v => m+1≤codegree vertices adj u v) witnesses 21
    intro ys subset distinct size
    exact strong_pair_22 vertices adj ys m distinct size (fun u hu => band u (subset hu)) bounds.1
  · apply independence_of_local_pairs (fun u v => 506≤codegree vertices adj u v) witnesses 2
    intro ys subset distinct size
    exact pair_506_in_three vertices adj ys m distinct size (fun u hu => band u (subset hu)) bounds.2.1

open TriangleFreeBound LowBandStructure798 in
theorem strong_triangle {N m : Nat} (tail : 1499≤m)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : witnesses.Nodup) (many : 253≤witnesses.length)
    (band : ∀ u∈witnesses,5*vertices.length≤10*(neighbours vertices colour c u).length+4*m)
    (fullCut : 2*TailJGeometry.sideLower m≤vertices.length) :
    ∃ u∈witnesses,∃ v∈witnesses,∃ w∈witnesses,u≠v ∧ v≠w ∧ w≠u ∧
      m+1≤(common vertices colour c u v).length ∧
      m+1≤(common vertices colour c v w).length ∧
      m+1≤(common vertices colour c w u).length := by
  classical
  let edge := fun u v => u∈witnesses ∧ v∈witnesses ∧ Strong vertices colour c (m+1) u v
  have symmetric : ∀ {u v},edge u v → edge v u := by
    intro u v h
    exact ⟨h.2.1,h.1,h.2.2.1.symm,by simpa [common_symm vertices colour c v u] using h.2.2.2⟩
  have bounds := band_independence tail vertices witnesses colour c band fullCut
  have independence : IndependenceBound edge witnesses 21 := by
    intro xs subset xsDistinct independent
    apply bounds.1 xs subset xsDistinct
    intro u hu v hv different adjacent
    exact independent u hu v hv different ⟨subset hu,subset hv,different,adjacent⟩
  apply Classical.byContradiction
  intro absent
  have free : TriangleFree edge := by
    intro u v w uv vw wu
    exact absent ⟨u,uv.1,v,uv.2.1,w,vw.2.1,uv.2.2.1,vw.2.2.1,wu.2.2.1,
      uv.2.2.2,vw.2.2.2,wu.2.2.2⟩
  have small := triangle_free_bound edge symmetric free witnesses distinct 21 independence
  have count : triangleBound 21=252 := by decide
  rw [count] at small
  omega

theorem separated_both_colours {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices left right : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (a b : Fin N) (leftNonempty : a ∈ left) (rightNonempty : b ∈ right)
    (band : ∀ u ∈ left++right, 5*vertices.length ≤
      10*(neighbours vertices colour green u).length+4*m)
    (cut : ∀ u ∈ left++right, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (smallCross : ∀ u ∈ left, ∀ v ∈ right, (common vertices colour green u v).length ≤ 505)
    (fullCut : 2*TailJGeometry.sideLower m≤vertices.length) :
    (∀ u ∈ left, ∀ v ∈ left,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) ∧
    (∀ u ∈ right, ∀ v ∈ right,
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length) := by
  have build (u v w : Fin N)
      (hu : u ∈ left++right) (hv : v ∈ left++right) (hw : w ∈ left++right)
      (uw : (common vertices colour green u w).length ≤ 505)
      (vw : (common vertices colour green v w).length ≤ 505) :
      m+8 ≤ (common vertices colour green u v).length ∧
      m+8 ≤ (common vertices colour red u v).length := by
    exact ⟨internal_codegree tail vertices colour green u v w
      (band u hu) (band v hv) (band w hw) uw vw fullCut,
      opposite_codegree tail vertices colour red green u v w
        (cut u hu) (cut v hv) (band w hw) uw vw fullCut⟩
  constructor
  · intro u hu v hv
    exact build u v b (List.mem_append_left right hu) (List.mem_append_left right hv)
      (List.mem_append_right left rightNonempty) (smallCross u hu b rightNonempty)
      (smallCross v hv b rightNonempty)
  · intro u hu v hv
    apply build u v a (List.mem_append_right left hu) (List.mem_append_right left hv)
      (List.mem_append_left right leftNonempty)
    · simpa only [LowBandStructure798.common_symm vertices colour green u a] using smallCross a leftNonempty u hu
    · simpa only [LowBandStructure798.common_symm vertices colour green v a] using smallCross a leftNonempty v hv

#print axioms Erdos556External.TailJCodegrees.band_independence
#print axioms Erdos556External.TailJCodegrees.strong_triangle
#print axioms Erdos556External.TailJCodegrees.separated_both_colours
end Erdos556External.TailJCodegrees
