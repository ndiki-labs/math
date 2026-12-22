module
import all C13Order45TuranReturn

/-! Christian Hissibini, private. In the last four-clique profile,
three dense eight-vertex pieces prevent a light vertex from using two
pieces. The contact bound uses actual paths in the existing block. -/
namespace Erdos556External.C13Order45ThreeMarkedCuts

open RamseyC12 C13PathsOnDisjointSets C12CliqueExteriorPaths
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem from_degree {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (minimum : ∀ x∈S,3≤(row G S x).card) {x : Fin n} (atX : x∈S) :
    ∃ y,Nonempty (On (relation G) 3 x y (↑S : Set (Fin n))) := by
  classical
  have paths (l : Nat) (length : l≤3) : ∃ y,Nonempty (On (relation G) l x y (↑S : Set (Fin n))) := by
    induction l with
    | zero => exact ⟨x,⟨⟨RamseyC9.Graph.SimplePath.single (relation G) x,fun _=>atX⟩⟩⟩
    | succ l ih =>
      obtain ⟨y,⟨P⟩⟩ := ih (by omega)
      let used := Finset.univ.image P.path.vertex
      have cap : used.card≤l+1 := Finset.card_image_le.trans (by simp)
      have atY : y∈used := Finset.mem_image.mpr ⟨Fin.last l,Finset.mem_univ _,P.path.last⟩
      have smaller : (used.erase y).card≤l := by rw [Finset.card_erase_of_mem atY];omega
      have degree := minimum y (tail_mem P)
      have missing : ¬row G S y⊆used.erase y := fun h=>by
        have := Finset.card_le_card h
        omega
      obtain ⟨z,hz,out⟩ := Finset.not_subset.mp missing
      obtain ⟨atZ,edge⟩ := Finset.mem_filter.mp hz
      have different : z≠y := fun eq=>(relation G).loopless y (eq ▸ edge)
      have safe (i : Fin (l+1)) : P.path.vertex i≠z := fun eq=>
        out (Finset.mem_erase.mpr ⟨different,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩⟩)
      exact ⟨z,⟨(priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.onSet)
        S P safe atZ edge⟩⟩
  exact paths 3 (by decide)

private theorem degree {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (S : Finset (Fin n)) (eight : S.card=8) (many : 21≤G.edgeCountIn S.toList)
    (x : Fin n) (hx : x∈S) : 3≤(row G S x).card := by
  have absent := T.maximal
  rw [show C13SmallCliqueMarkedBlocks.clique T.a=4 by rw [four];decide] at absent
  have upper := C13Order45TuranReturn.inducedCap (r:=4) G (S.erase x) absent
  rw [Finset.card_erase_of_mem hx,eight,show SimpleGraph.turanNumber (8-1) 4=18 by
    rw [SimpleGraph.turanNumber_eq];decide] at upper
  have erased := (lowerDelete%) G S hx
  have fits : (row G (S.erase x) x).card≤(row G S x).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
  omega

theorem cut {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (avoid : ¬G.ContainsCycle 13) (B : Fin 3→Finset (Fin n))
    (cover : ∀ v∈marked T,∃ i,v∈B i)
    (within : ∀ i,B i⊆marked T)
    (apart : ∀ i j,i≠j→Disjoint (B i) (B j))
    (size : ∀ i,(B i).card=8) (dense : ∀ i,21≤G.edgeCountIn (B i).toList)
    (lightSize : (light T).card=5) : directed G (marked T) (light T)≤40 := by
  classical
  have onePiece (z : Fin n) (hz : z∈light T) {i j : Fin 3} {v w : Fin n}
      (hv : v∈B i) (hw : w∈B j) (first : (relation G).Adj v z)
      (last : (relation G).Adj z w) : i=j := by
    by_contra diff
    obtain ⟨a,⟨P⟩⟩ := from_degree G (B i) (degree T four _ (size i) (dense i)) hv
    obtain ⟨b,⟨Q⟩⟩ := from_degree G (B j) (degree T four _ (size j) (dense j)) hw
    let R : On (relation G) 3 a v (↑(B i) : Set (Fin n)) :=
      ⟨P.path.reverse,fun t=>P.contained (Fin.rev t)⟩
    let point : On (relation G) 0 z z ({z} : Set (Fin n)) :=
      ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>rfl⟩
    have off : z∉marked T := (Finset.mem_sdiff.mp hz).2
    have left : Disjoint (↑(B i) : Set (Fin n)) {z} :=
      Set.disjoint_singleton_right.mpr (fun here=>off (within i here))
    have right : Disjoint ((↑(B i) : Set (Fin n))∪{z}) (↑(B j) : Set (Fin n)) := by
      apply Set.disjoint_left.mpr
      intro x source target
      rcases source with old|new
      · exact Finset.disjoint_left.mp (apart i j diff) old target
      have same : x=z := new
      exact off (same ▸ within j target)
    let P' := connect (connect R point left first) Q right last
    have aM : a∈marked T := within i (tail_mem P)
    have bM : b∈marked T := within j (tail_mem Q)
    have aMany : 2≤(attachments G T.vertices a).card := (Finset.mem_filter.mp aM).2
    have bMany : 0<(attachments G T.vertices b).card := by
      have h : 2≤(attachments G T.vertices b).card := (Finset.mem_filter.mp bM).2
      omega
    obtain ⟨l,r,labels,lead,trail⟩ := distinct_labels aMany bMany
    have fourVertices : C13SmallCliqueMarkedBlocks.clique T.a=4 := by rw [four];decide
    apply avoid
    apply C13CliqueRestrictedEar.forbidden_length G T.vertices T.complete (p:=8) (by omega) (by decide)
    refine ⟨a,b,l,r,labels,lead,trail,P'.path,?_⟩
    intro t hits
    have belongs : P'.path.vertex t∈(↑(B i) : Set (Fin n))∪{z}∪(↑(B j) : Set (Fin n)) :=
      P'.contained t
    have actual : P'.path.vertex t∈exterior T := by
      rcases belongs with (old|new)|other
      · exact (Finset.mem_filter.mp (within i old)).1
      · exact (show P'.path.vertex t=z from new).symm ▸ (Finset.mem_sdiff.mp hz).1
      exact (Finset.mem_filter.mp (within j other)).1
    exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) actual hits
  have each (z : Fin n) (hz : z∈light T) : (row G (marked T) z).card≤8 := by
    by_cases empty : (row G (marked T) z).card=0
    · omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(row G (marked T) z).card by omega)
    obtain ⟨vM,edge⟩ := Finset.mem_filter.mp hv
    obtain ⟨i,inside⟩ := cover v vM
    have subset : row G (marked T) z⊆B i := by
      intro x hx
      obtain ⟨xM,other⟩ := Finset.mem_filter.mp hx
      obtain ⟨j,place⟩ := cover x xM
      have eq := onePiece z hz inside place ((relation G).symmetric edge) other
      exact eq.symm ▸ place
    exact (Finset.card_le_card subset).trans_eq (size i)
  rw [symmetric G (marked T) (light T),directed_rows]
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,Nat.nsmul_eq_mul,lightSize] at sum
  exact sum

#print axioms cut
end Erdos556External.C13Order45ThreeMarkedCuts
