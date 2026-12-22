module
import all Erdos556External.ShortTailAttachments

/-! Private #556, Christian Hissibini. The residual is recruited from
actual contacts, after actual mixed/distinct cycles have been excluded.
Candidate. The disjunction below is not a proof of its own refutation.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Prepared.short_residual_of_no_closure {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (room : P.window.lastOffset+4≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k)
    (noOdd : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3))
    (noEven : ¬ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)) :
    ((if P.red_first then H else G).Adj u (P.window.outer 0) ∧
      (if P.red_first then H else G).Adj u (P.window.outer (Fin.last P.window.anchors)) ∧
      ∀ i : Fin 3,¬P.shortCommon u (P.window.outer 0) i ∧
        ¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i) ∨
    ∃ z : Fin 3,P.shortCommon u (P.window.outer 0) z ∧
      P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) z ∧
      (∀ i : Fin 3,P.shortCommon u (P.window.outer 0) i ∨
        P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i → i=z) ∧
      (if P.red_first then G else H).Adj u (P.window.outer 0) ∧
      (if P.red_first then G else H).Adj u (P.window.outer (Fin.last P.window.anchors)) := by
  have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using avoid ⟨0,by omega⟩
  have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using avoid (Fin.last (2*P.window.anchors))
  have firstChoice := P.short_direct_or_common covers u _ inside (P.window.outer_mem 0) notFirst
  have lastChoice := P.short_direct_or_common covers u _ inside (P.window.outer_mem _) notLast
  by_cases directFirst : (if P.red_first then H else G).Adj u (P.window.outer 0)
  · have noLast : ∀ i : Fin 3,¬P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) i := by
      intro i common
      exact noOdd (P.close_short_mixed_last room u inside avoid i common directFirst)
    have directLast : (if P.red_first then H else G).Adj u
        (P.window.outer (Fin.last P.window.anchors)) := by
      rcases lastChoice with direct | ⟨i,common⟩
      · exact direct
      · exact False.elim (noLast i common)
    refine Or.inl ⟨directFirst,directLast,?_⟩
    intro i
    exact ⟨fun common => noOdd (P.close_short_mixed_first room u inside avoid i common directLast),noLast i⟩
  · have directLastFalse : ¬(if P.red_first then H else G).Adj u
        (P.window.outer (Fin.last P.window.anchors)) := by
      intro direct
      rcases firstChoice with first | ⟨i,common⟩
      · exact directFirst first
      · exact noOdd (P.close_short_mixed_first room u inside avoid i common direct)
    obtain ⟨i,first⟩ := firstChoice.resolve_left directFirst
    obtain ⟨j,last⟩ := lastChoice.resolve_left directLastFalse
    have pairs : ∀ a b : Fin 3,P.shortCommon u (P.window.outer 0) a →
        P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) b → a=b := by
      intro a b left right
      apply Classical.byContradiction
      intro different
      exact noEven (P.close_short_distinct room u inside avoid a b different left right)
    have same := pairs i j first last
    have redFirst : (if P.red_first then G else H).Adj u (P.window.outer 0) := by
      rcases P.cover_red_blue covers u _ notFirst with red | blue
      · exact red
      · exact False.elim (directFirst blue)
    have redLast : (if P.red_first then G else H).Adj u
        (P.window.outer (Fin.last P.window.anchors)) := by
      rcases P.cover_red_blue covers u _ notLast with red | blue
      · exact red
      · exact False.elim (directLastFalse blue)
    refine Or.inr ⟨i,first,same ▸ last,?_,redFirst,redLast⟩
    intro k either
    rcases either with left | right
    · exact (pairs k j left last).trans same.symm
    · exact (pairs i k first right).symm

theorem Prepared.short_red_pair_contacts {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (red : (if P.red_first then G else H).Adj u v) (start : Nat) (small : start≤1) :
    ∃ i : Fin 3,start≤i.val ∧ i.val≤start+1 ∧ P.shortCommon u v i := by
  obtain ⟨j,edges⟩ := MaximalCycleClosingWindows.common_two_from_red_exterior_edge P.four
    (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
    P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum
    (cycleStep P.window.base (P.window.lastOffset+1+start)) u v
    (P.outside u uIn) (P.outside v vIn) different red
  refine ⟨⟨start+j.val,by have := j.isLt;omega⟩,
    (by change start≤start+j.val;omega),
    (by change start+j.val≤start+1;have := j.isLt;omega),?_⟩
  change (if P.red_first then H else G).Adj u
    (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+(start+j.val)))) ∧
    (if P.red_first then H else G).Adj v
    (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+(start+j.val))))
  simpa only [cycleStep_add,Nat.add_assoc] using edges

end Erdos556External.AlternatingCycleWindow
