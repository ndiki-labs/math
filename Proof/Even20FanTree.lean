module
import all Even20FanBounds

namespace Erdos556External.Even20FanTree
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd29FanData
set_option autoImplicit false
universe u

private instance {q : Nat} (S : Bounds q) (route : List (Label q)) : Decidable (certBounds S route) := by
  unfold certBounds
  infer_instance

inductive Plan (q : Nat) where
  | branch (e : Label q × Label q) (no yes : Plan q)
  | direct (route : List (Label q))
  | cover (W : Cover q)

def check {q : Nat} (S : Bounds q) : Plan q → Bool
  | .branch e no yes => check (S.test e false) no && check (S.test e true) yes
  | .direct route => decide (certBounds S route)
  | .cover W => decide (Even20FanBounds.Valid S W ∧ Even20FanBounds.Tight S W)

theorem exclude {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+6≤4*δ) (stock : 36≤δ)
    (long : 14≤p) (width : q≤6) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c) (S : Bounds q)
    (lower : ∀ i j,S.known i j=true → G.Adj (labels b c i) (labels b c j))
    (upper : ∀ i j,G.Adj (labels b c i) (labels b c j) → S.upper i j=true)
    (plan : Plan q) (ready : check S plan=true) : False := by
  let L := labels b c
  induction plan generalizing S with
  | direct route =>
    exact Even20FanBounds.exclude G minimum margin stock long width P Q apart standard detour b c different
      S lower upper (Or.inl ⟨route,of_decide_eq_true ready⟩)
  | cover W =>
    exact Even20FanBounds.exclude G minimum margin stock long width P Q apart standard detour b c different
      S lower upper (Or.inr ⟨W,of_decide_eq_true ready⟩)
  | branch e no yes ihNo ihYes =>
    obtain ⟨readyNo,readyYes⟩ := Bool.and_eq_true_iff.mp ready
    by_cases actual : G.Adj (L e.1) (L e.2)
    · apply ihYes (S.test e true) ?_ ?_ readyYes
      · intro i j hit
        change (S.known i j || (true && sameEdge i j e.1 e.2))=true at hit
        rcases Bool.or_eq_true_iff.mp hit with usual|extra
        · exact lower _ _ usual
        rcases of_decide_eq_true (Bool.and_eq_true_iff.mp extra).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact actual
        exact actual.symm
      intro i j hit
      change (S.upper i j && (true || !sameEdge i j e.1 e.2))=true
      simp [upper i j hit]
    apply ihNo (S.test e false) ?_ ?_ readyNo
    · intro i j hit
      apply lower i j
      simpa only [Bounds.test,Bool.false_and,Bool.or_false] using hit
    intro i j hit
    change (S.upper i j && (false || !sameEdge i j e.1 e.2))=true
    simp only [Bool.false_or,Bool.and_eq_true,Bool.not_eq_true']
    refine ⟨upper i j hit,Bool.eq_false_of_not_eq_true ?_⟩
    intro extra
    apply actual
    rcases of_decide_eq_true extra with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hit
    exact hit.symm

#print axioms exclude
end Erdos556External.Even20FanTree
