module
import all C13Order47TriangleTwelveCoreReal
import all C13Order45TuranReturn

/-! For the two core codes allowed one more edge, a chord makes every
five-contact exterior row close a cycle of exactly thirteen vertices. -/
namespace Erdos556External.C13Order47TriangleTwelveExceptional

open RamseyC12 C13PathsOnDisjointSets C13Order47TriangleTwelveCoreCheck
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf embedding)
open C13Order43MotifPaid (support)
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def paths (c : Nat) : List (List V) :=
  if c=28 then [
  [0, 13, 15, 14, 12, 11, 10, 9, 8, 3, 2, 1],
  [10, 9, 8, 3, 2, 1, 0, 13, 15, 14, 12, 11],
  [5, 6, 7, 8, 3, 2, 1, 0, 13, 15, 14, 12],
  [8, 3, 2, 1, 0, 13, 15, 14, 12, 11, 10, 9],
  [2, 1, 0, 13, 15, 14, 12, 11, 10, 9, 8, 3],
  [0, 13, 14, 12, 11, 10, 9, 8, 3, 4, 5, 6],
  [4, 5, 6, 7, 8, 3, 2, 1, 0, 13, 15, 14],
  [13, 0, 1, 2, 3, 8, 9, 10, 11, 12, 14, 15],
  [14, 12, 11, 10, 9, 8, 3, 2, 1, 0, 13, 15],
  [1, 0, 13, 15, 14, 12, 11, 10, 9, 8, 3, 2],
  [6, 5, 4, 3, 8, 9, 10, 11, 12, 14, 15, 13],
  [9, 8, 3, 2, 1, 0, 13, 15, 14, 12, 11, 10],
  [0, 1, 2, 3, 8, 9, 10, 11, 12, 14, 13, 15],
  [0, 1, 2, 3, 8, 9, 10, 11, 12, 14, 15, 13],
  [5, 6, 7, 8, 3, 2, 1, 0, 13, 14, 12, 11],
  [11, 10, 9, 8, 3, 2, 1, 0, 13, 15, 14, 12],
  [12, 11, 10, 9, 8, 3, 2, 1, 0, 13, 15, 14]] else
  if c=35 then [
  [0, 13, 15, 14, 12, 11, 10, 9, 4, 3, 2, 1],
  [10, 9, 4, 3, 2, 1, 0, 13, 15, 14, 12, 11],
  [12, 11, 10, 9, 4, 3, 2, 1, 0, 13, 15, 14],
  [2, 1, 0, 13, 15, 14, 12, 11, 10, 9, 4, 3],
  [8, 7, 6, 5, 4, 9, 10, 11, 12, 14, 15, 13],
  [13, 0, 1, 2, 3, 4, 9, 10, 11, 12, 14, 15],
  [0, 13, 15, 14, 12, 11, 10, 9, 4, 5, 6, 7],
  [3, 2, 1, 0, 13, 15, 14, 12, 11, 10, 9, 4],
  [9, 4, 3, 2, 1, 0, 13, 15, 14, 12, 11, 10],
  [11, 10, 9, 4, 3, 2, 1, 0, 13, 15, 14, 12],
  [5, 6, 7, 8, 9, 4, 3, 2, 1, 0, 13, 14],
  [0, 1, 2, 3, 4, 9, 10, 11, 12, 14, 15, 13],
  [1, 0, 13, 14, 12, 11, 10, 9, 4, 5, 6, 7],
  [1, 0, 13, 15, 14, 12, 11, 10, 9, 4, 3, 2],
  [0, 1, 2, 3, 4, 9, 10, 11, 12, 14, 13, 15],
  [6, 7, 8, 9, 4, 3, 2, 1, 0, 13, 14, 12]] else
  []

private def Valid (c : Nat) (w : List V) : Prop :=
  w.length=12 ∧ w.Nodup ∧
    ∀ i : Fin 11, Links c (force c) (force c) (w.getD i.val 0) (w.getD (i.val+1) 0)

private instance (c : Nat) (w : List V) : Decidable (Valid c w) := by
  unfold Valid
  infer_instance

private abbrev allowed :=
  (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.allowed) 1 5

private def spans (w S : List V) : Bool :=
  S.contains (w.getD 0 0) && S.contains (w.getD 11 0)

private theorem checked (c : Nat) (special : c=28 ∨ c=35) :
    (paths c).all (fun w=>decide (Valid c w))=true ∧
    allowed.all (fun S=>(paths c).any (fun w=>spans w S))=true := by
  rcases special with rfl|rfl <;> decide +kernel

theorem rows {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (P : C13Order45MaxChord.Pick T) (special : P.code=28 ∨ P.code=35)
    (avoid : ¬G.ContainsCycle 13) {z : Fin n} (inside : z∈exterior T) :
    (support v z).length≤4 := by
  by_contra! many
  let S : List V := (support v z).take 5
  have sub : S.Sublist (support v z) := List.take_sublist _ _
  have seat : S∈allowed :=
    (priorTuran% C13Order43MotifModel Erdos556External.C13Order43MotifModel.member) 1
      (sub.trans List.filter_sublist) (by change ((support v z).take 5).length=5; rw [List.length_take];omega)
      ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.permitted) v inside sub avoid)
  obtain ⟨w,seen,both⟩ := List.any_eq_true.mp (List.all_eq_true.mp (checked P.code special).2 S seat)
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨len,once,steps⟩ : Valid P.code w :=
    of_decide_eq_true (List.all_eq_true.mp (checked P.code special).1 w seen)
  let F := embedding v
  have link {x y : V} (h : Links P.code (force P.code) (force P.code) x y) :
      (relation G).Adj (F x) (F y) := by
    apply (priorTuran% C13Order47TriangleTwelveCoreCheck Erdos556External.C13Order47TriangleTwelveCoreCheck.liveEdge)
    rcases h with basic|⟨_,eq⟩|eq|eq
    · exact basics v _ basic
    all_goals exact eq ▸ actualChord v P
  let C : On (relation G) 11 (F (w.getD 0 0)) (F (w.getD 11 0)) (Set.range F) := by
    refine ⟨⟨fun i=>F (w.getD i.val 0),?_,rfl,rfl,fun i=>link (steps i)⟩,fun i=>⟨_,rfl⟩⟩
    intro i j eq
    exact Fin.ext ((once.getD_inj (len.symm ▸ i.isLt) (len.symm ▸ j.isLt)).mp (F.injective eq))
  let X : On (relation G) 0 z z {z} :=
    ⟨⟨fun _=>z,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
      fun _=>rfl⟩
  have separate : Disjoint (Set.range F) ({z} : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro x hit eq
    change x=z at eq
    subst x
    exact (priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh) v inside hit
  have leftEdge : G.adj z (F (w.getD 0 0))=true :=
    (List.mem_filter.mp (sub.subset (List.contains_iff_mem.mp left))).2
  have rightEdge : G.adj z (F (w.getD 11 0))=true :=
    (List.mem_filter.mp (sub.subset (List.contains_iff_mem.mp right))).2
  exact avoid (closes G (connect C X separate ((relation G).symmetric rightEdge)) leftEdge)

#print axioms rows
end Erdos556External.C13Order47TriangleTwelveExceptional
