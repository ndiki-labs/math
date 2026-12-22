module
import all Erdos556External.BipartiteGRSReduction
import all Erdos556External.EvenFourCycleInequality116
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Christian Hissibini. Apply the exact bipartite path bound on the
induced union of the two neighbourhoods, where no ambient isolates can
distort the two side sizes. Bind it to the four-cycle estimate. -/
namespace Erdos556External.EvenTriangleCutBudget

open SimpleGraph Erdos556.OddWindows ActualOddBase
open BipartiteGRSReduction (Bound population)
open BipartiteDisconnectedGRS (Part)
open BipartiteComponentBudget (bound)
open EvenEdgeNeighbourhoods116 (cut NoTriangle)
open EvenFourCycleInequality116 (LocalBound excess)
open scoped Classical
set_option autoImplicit false
universe u

def EvenPathBudget (c : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool), (∀ x y,G.Adj x y → side x≠side y) →
    (¬ Nonempty (Path G.Adj (2*c+2))) → Bound G side c

private theorem envelope {c a b : ℚ} (hc : 0≤c) (ha : 0≤a) (hb : 0≤b) :
    bound c (min a b) (max a b) ≤ c*(max a (2*c)+max b (2*c)-2*c) := by
  have roomA : a≤max a (2*c) := le_max_left _ _
  have roomB : b≤max b (2*c) := le_max_left _ _
  have baseA : 2*c≤max a (2*c) := le_max_right _ _
  have baseB : 2*c≤max b (2*c) := le_max_right _ _
  have factor : max a b≤max a (2*c)+max b (2*c)-2*c := by
    apply max_le
    · linarith
    · linarith
  have upper := mul_le_mul_of_nonneg_left factor hc
  by_cases tiny : min a b≤c
  · rw [bound,if_pos tiny]
    exact (mul_le_mul_of_nonneg_right tiny (ha.trans (le_max_left _ _))).trans upper
  by_cases medium : min a b≤2*c
  · simpa [bound,tiny,medium] using upper
  rw [bound,if_neg tiny,if_neg medium,min_add_max]
  exact mul_le_mul_of_nonneg_left (by linarith) hc

private theorem degree_cap (c d : ℚ) : max (d-1) (2*c)=d-1+excess c d := by
  unfold excess
  by_cases small : d-1≤2*c
  · rw [max_eq_right small,max_eq_right (by linarith : 0≤2*c+1-d)]
    ring
  · rw [max_eq_left (by linarith : 2*c≤d-1),max_eq_left (by linarith : 2*c+1-d≤0)]
    ring

theorem cut_bounds {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (noTriangle : NoTriangle G) (c : Nat) (budget : EvenPathBudget.{u} c)
    (noCycle : ¬ (labelled G).HasCycleLength (2*c+4)) : LocalBound G (c : ℚ) := by
  classical
  intro edge
  let a := edge.fst
  let b := edge.snd
  let A := EvenEdgeNeighbourhoods116.side G a b
  let B := EvenEdgeNeighbourhoods116.side G b a
  let vertices : Set V := A ∪ B
  let C := cut G a b
  let H := C.induce vertices
  let part (x : vertices) := if x.val ∈ A then false else true
  have separate : Disjoint A B := EvenEdgeNeighbourhoods116.sides_disjoint noTriangle edge.adj
  have bNotA {x : V} (hx : x ∈ B) : x ∉ A := fun same => Set.disjoint_left.1 separate same hx
  have proper (x y : vertices) (adjacent : H.Adj x y) : part x≠part y := by
    have original : C.Adj x.val y.val := adjacent
    rcases original.2 with ⟨xA,yB⟩ | ⟨xB,yA⟩
    · intro same
      change (if x.val∈A then false else true) = (if y.val∈A then false else true) at same
      rw [ite_eq_left (show x.val∈A from xA),ite_eq_right (bNotA yB)] at same
      cases same
    · intro same
      change (if x.val∈A then false else true) = (if y.val∈A then false else true) at same
      rw [ite_eq_right (bNotA xB),ite_eq_left (show y.val∈A from yA)] at same
      cases same
  have leftPlace {x : vertices} (first : part x=false) : x.val ∈ A := by
    by_contra outside
    simp [part,outside] at first
  have rightPlace {x : vertices} (second : part x=true) : x.val ∈ B := by
    rcases x.property with inA | inB
    · simp [part,inA] at second
    · exact inB
  let leftEquiv : Part part false ≃ A := {
    toFun := fun x => ⟨x.val.val,leftPlace x.property⟩
    invFun := fun x => ⟨⟨x.val,.inl x.property⟩,by simp [part,x.property]⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl }
  let rightEquiv : Part part true ≃ B := {
    toFun := fun x => ⟨x.val.val,rightPlace x.property⟩
    invFun := fun x => ⟨⟨x.val,.inr x.property⟩,by simp [part,bNotA x.property]⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl }
  have noPath : ¬ Nonempty (Path H.Adj (2*c+2)) := by
    rintro ⟨P⟩
    apply EvenEdgeNeighbourhoods116.path_free edge.adj noTriangle c noCycle
    exact ⟨⟨fun i => (P.vertex i).val,fun _ _ same => P.injective (Subtype.ext same),
      fun i => P.step i⟩⟩
  have numerical := budget vertices H part proper noPath
  have xSize : population part false=Nat.card A := Nat.card_congr leftEquiv
  have ySize : population part true=Nat.card B := Nat.card_congr rightEquiv
  have da : 1≤G.degree a := (G.degree_pos_iff_exists_adj a).2 ⟨b,edge.adj⟩
  have db : 1≤G.degree b := (G.degree_pos_iff_exists_adj b).2 ⟨a,edge.adj.symm⟩
  have xDegree : (Nat.card A : ℚ)=(G.degree a : ℚ)-1 := by
    change (Nat.card (EvenEdgeNeighbourhoods116.side G a b) : ℚ) = _
    rw [EvenFourCycleCounts116.side_card edge.adj,Nat.cast_sub da] <;> norm_num
  have yDegree : (Nat.card B : ℚ)=(G.degree b : ℚ)-1 := by
    change (Nat.card (EvenEdgeNeighbourhoods116.side G b a) : ℚ) = _
    rw [EvenFourCycleCounts116.side_card edge.adj.symm,Nat.cast_sub db] <;> norm_num
  have cover : C.support ⊆ vertices := by
    intro v supp
    obtain ⟨w,adjacent⟩ := (mem_support C).1 supp
    exact adjacent.2.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have edges : H.edgeFinset.card=Nat.card C.edgeSet := by
    have inducedCount := card_edgeFinset_induce_of_support_subset (G := C) (s := vertices) cover
    have canonical : Nat.card (C.induce vertices).edgeSet=Nat.card C.edgeSet := by
      simpa only [← card_edgeSet,← Nat.card_eq_fintype_card] using inducedCount
    have actual : H.edgeFinset.card=Nat.card H.edgeSet := by
      rw [Nat.card_eq_fintype_card,card_edgeSet]
    exact actual.trans canonical
  change (H.edgeFinset.card : ℚ)≤bound c (min (population part false : ℚ) (population part true : ℚ))
    (max (population part false : ℚ) (population part true : ℚ)) at numerical
  rw [xSize,ySize,edges] at numerical
  have boundary := envelope (c := (c : ℚ)) (a := (Nat.card A : ℚ)) (b := (Nat.card B : ℚ))
    (by positivity) (by positivity) (by positivity)
  rw [xDegree,yDegree] at numerical
  simp only [xDegree,yDegree,degree_cap] at boundary
  exact numerical.trans boundary

/-- The actual triangle-free graph contradicts the relaxed ramp once
the required bipartite path bound has been discharged. -/
theorem contradiction {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : Nat} (large : 116≤k) (size : Fintype.card V≤8*k-3)
    (dense : EvenTriangleRamp116.ramp k (Fintype.card V) < (G.edgeFinset.card : ℚ))
    (budget : EvenPathBudget.{u} (k-2))
    (noTriangle : NoTriangle G) (noCycle : ¬ (labelled G).HasCycleLength (2*k)) : False := by
  have localBounds := cut_bounds G noTriangle (k-2) budget
    (fun cycle => noCycle (by simpa only [show 2*(k-2)+4=2*k by omega] using cycle))
  have global := EvenFourCycleInequality116.edge_coefficient G noTriangle ((k-2 : Nat) : ℚ)
    (by positivity) localBounds
  have exactOffset : ((k-2 : Nat) : ℚ)=(k : ℚ)-2 := by
    rw [Nat.cast_sub (by omega : 2≤k)]
    norm_num
  rw [exactOffset] at global
  apply EvenTriangleRamp116.contradiction (k := (k : ℚ)) (s := (Fintype.card V : ℚ))
    (by exact_mod_cast large) _ dense global
  have castN : ((8*k-3 : Nat) : ℚ)=8*(k : ℚ)-3 := by
    rw [Nat.cast_sub (by omega : 3≤8*k)]
    push_cast
    ring
  rw [← castN]
  exact_mod_cast size

#check cut_bounds
#check contradiction
#print axioms cut_bounds
#print axioms contradiction

end Erdos556External.EvenTriangleCutBudget
