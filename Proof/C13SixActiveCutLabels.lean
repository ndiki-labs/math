module
public meta import Lean.PrivateName
import all C13SixMarkedComponents

/-! Christian Hissibini, private. Preserve the actual light vertices
of the peeled cut so their attachment charge is disjoint from the marked charge. -/
namespace Erdos556External.C13SixActiveCutLabels

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13CliqueSevenBipartiteCore
open C13SixThirtyFastArithmetic
open C13PartitionEdgeLedger (directed symmetric)
open C13CliqueTenRowLedger (row directed_rows)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "activeFromComponent%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixActiveDebit
    `Erdos556External.C13SixActiveDebit.from_component))

def cutCap (width active : Nat) : Nat :=
  if active=0 then C13CliqueSixActiveCut.emptyCap width else 2*width+active-6

private theorem capTable : ∀ l : Fin 32,∀ c : Fin 32,3≤c.val→c.val≤l.val→
    C13CliqueSixCoreLight.lightCap l.val c.val≤fastCap (l.val-3)+l.val := by decide +kernel

theorem paid {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n} (M : Shortest G f 6)
    (long : 11≤M.length) (brief : M.length≤13) (W : Finset (Fin n)) (size : W.card≤31)
    (avoid : ¬G.ContainsCycle 13) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    let H := marked G f W
    let L := W\H
    ∃ X⊆L,(X.card=0 ∨ 3≤X.card) ∧ directed G H L≤cutCap W.card X.card ∧
      (∀ x∈X,(slots M x).card=0) ∧
      (0<X.card→G.edgeCountIn L.toList≤fastCap (L.card-3)+L.card) := by
  classical
  intro H L
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have lRoom := (Finset.card_le_card lW).trans size
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have shape := Finset.card_union_of_disjoint apart
  rw [cover] at shape
  have free : Free G H L := by
    intro x hx y hy
    rw [cover]
    exact no_six M long out hx hy
  rcases C13CliqueSixActiveCut.peel G H L with empty|⟨D,alive⟩
  · refine ⟨∅,Finset.empty_subset _,Or.inl rfl,?_,by simp,by simp⟩
    simpa only [cutCap,Finset.card_empty,ite_true,←shape] using empty
  have sep := apart.mono D.left_sub D.right_sub
  have safe := free_mono free D.left_sub D.right_sub
  obtain ⟨z,hz⟩ := alive
  obtain ⟨Q⟩ := component G D.left D.right sep safe D.liveLeft D.liveRight z hz
  have marked : 3≤D.left.card := Q.left_size ▸ Finset.card_le_card Q.left_sub
  have active : 3≤D.right.card := Q.right_size.trans (Finset.card_le_card Q.right_sub)
  have localSize := Finset.card_le_card Q.right_sub
  have totalSize := Finset.card_le_card D.right_sub
  have light := C13CliqueSixCoreLight.paid Q apart D.left_sub D.right_sub free lRoom avoid
  have cFit : Q.right.card≤L.card := localSize.trans totalSize
  have lightCap := light.trans (capTable ⟨L.card,by omega⟩ ⟨Q.right.card,by omega⟩ Q.right_size cFit)
  have quiet (y : Fin n) (hy : y∈D.right) : (row G D.left y).card=3 ∧ (slots M y).card=0 := by
    have pos : 0<(row G D.left y).card := by have := D.liveRight y hy;omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    obtain ⟨xD,e⟩ := Finset.mem_filter.mp hx
    obtain ⟨C⟩ := component G D.left D.right sep safe D.liveLeft D.liveRight x xD
    have yes : y∈row G D.right x := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans e⟩
    rw [C.left_rows x C.anchor] at yes
    refine ⟨by rw [C.right_rows y yes,C.left_size],?_⟩
    rw [(activeFromComponent%) M long brief out off D.left_sub D.right_sub C yes,Finset.card_empty]
  have exact : directed G D.left D.right=3*D.right.card := by
    rw [symmetric G D.left D.right,directed_rows,Finset.sum_congr rfl (fun y hy=>(quiet y hy).1),
      Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have fee := D.bill
  refine ⟨D.right,D.right_sub,Or.inr active,?_,fun y hy=>(quiet y hy).2,fun _=>lightCap⟩
  rw [cutCap,ite_eq_right (by omega : D.right.card≠0)]
  omega

#print axioms paid
end Erdos556External.C13SixActiveCutLabels

