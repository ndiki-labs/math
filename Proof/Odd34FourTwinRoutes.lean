module
import all Odd35LowPhysical

namespace Erdos556External.Odd34FourTwinRoutes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd35LowPhysical Odd35LocalRoute
set_option autoImplicit false
universe u

def interior (x : Fin 7) : Prop := 1≤x.val ∧ x.val≤3

instance (x : Fin 7) : Decidable (interior x) := by unfold interior; infer_instance

def lower (x y : Fin 7) : Prop :=
  (x.val<5 ∧ y.val<5 ∧ x≠y ∧ ¬((x=0 ∧ y=4) ∨ (x=4 ∧ y=0))) ∨
  ((x=0 ∨ x=4) ∧ (y=5 ∨ y=6)) ∨
  ((y=0 ∨ y=4) ∧ (x=5 ∨ x=6)) ∨ (x=5 ∧ y=6) ∨ (x=6 ∧ y=5)

instance (x y : Fin 7) : Decidable (lower x y) := by unfold lower; infer_instance

def edge (x y : Fin 7) : Option (Fin 7)→Option (Fin 7)→Prop
  | some a,some b => lower a b
  | none,some b | some b,none => b=x ∨ b=y
  | none,none => False

instance (x y : Fin 7) (a b : Option (Fin 7)) : Decidable (edge x y a b) := by
  cases a <;> cases b <;> unfold edge <;> infer_instance

private def routes : List ((Fin 7×Fin 7)×List (Option (Fin 7))) := [
  ((0,1),[some 0,none,some 1,some 2,some 3,some 4]),
  ((0,2),[some 0,none,some 2,some 1,some 3,some 4]),
  ((0,3),[some 0,none,some 3,some 1,some 2,some 4]),
  ((1,2),[some 0,some 1,none,some 2,some 3,some 4]),
  ((1,3),[some 0,some 1,none,some 3,some 2,some 4]),
  ((1,4),[some 0,some 2,some 3,some 1,none,some 4]),
  ((1,5),[some 0,some 1,none,some 5,some 6,some 4]),
  ((1,6),[some 0,some 1,none,some 6,some 5,some 4]),
  ((2,3),[some 0,some 1,some 2,none,some 3,some 4]),
  ((2,4),[some 0,some 1,some 3,some 2,none,some 4]),
  ((2,5),[some 0,some 1,some 2,none,some 5,some 4]),
  ((2,6),[some 0,some 1,some 2,none,some 6,some 4]),
  ((3,4),[some 0,some 1,some 2,some 3,none,some 4]),
  ((3,5),[some 0,some 1,some 3,none,some 5,some 4]),
  ((3,6),[some 0,some 1,some 3,none,some 6,some 4])
]

private def route (a b : Fin 7) : List (Option (Fin 7)) :=
  ((routes.find? fun w=>decide (w.1=(a,b))).map Prod.snd).getD []

private theorem valid (x y : Fin 7) (sorted : x<y) (inside : interior x ∨ interior y) :
    Detour (q:=4) (some (0:Fin 7)) (some 4) (route x y) (edge x y) := by
  have audited : ∀ x y : Fin 7, x<y → interior x ∨ interior y →
      Detour (q:=4) (some (0:Fin 7)) (some 4) (route x y) (edge x y) := by decide +kernel
  exact audited x y sorted inside

theorem close {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (b c : Exterior P Q apart) (different : b≠c)
    (known : ∀ x y : Fin 7,lower x y→G.Adj (labels b c x) (labels b c y))
    (z : Exterior P Q apart) (zb : z≠b) (zc : z≠c) (x y : Fin 7) (ne : x≠y)
    (inside : interior x ∨ interior y)
    (left : G.Adj (labels b c x) z.val.val) (right : G.Adj (labels b c y) z.val.val) :
    OutsideExtension P Q := by
  let label := labels b c
  let withZ (a : Option (Fin 7)) : V := a.elim z.val.val label
  have avoidsZ (a : Fin 7) : label a≠z.val.val := by
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ a
    · intro i eq
      apply z.property i
      apply Subtype.ext
      change Q.vertex i=z.val.val
      simpa [label,labels] using eq
    intro i eq
    have cases : i=0 ∨ i=1 := by omega
    rcases cases with rfl|rfl
    · have tag : label (Fin.natAdd 5 (0:Fin 2))=b.val.val := by
        dsimp only [label,labels]
        rw [Fin.append_right]
        rfl
      exact zb (Subtype.ext (Subtype.ext (eq.symm.trans tag)))
    have tag : label (Fin.natAdd 5 (1:Fin 2))=c.val.val := by
      dsimp only [label,labels]
      rw [Fin.append_right]
      rfl
    exact zc (Subtype.ext (Subtype.ext (eq.symm.trans tag)))
  have named : Function.Injective withZ := by
    intro a d equal
    cases a with
    | none =>
      cases d with
      | none => rfl
      | some d => exact (avoidsZ d equal.symm).elim
    | some a =>
      cases d with
      | none => exact (avoidsZ a equal).elim
      | some d => exact congrArg some (labels_inj b c different equal)
  have safe (i : Fin (p+1)) (a : Option (Fin 7)) : P.vertex i≠withZ a := by
    cases a with
    | none => exact z.val.property i
    | some a => exact away b c i a
  have start : withZ (some 0)=Q.vertex 0 := label_first b c
  have finish : withZ (some 4)=Q.vertex 4 := label_last b c
  have forward (a d : Fin 7) (lt : a<d) (active : interior a ∨ interior d)
      (l : G.Adj (label a) z.val.val) (r : G.Adj (label d) z.val.val) :
      OutsideExtension P Q := by
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some 4) start finish
      (route a d) (edge a d) (valid a d lt active) ?_
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => exact h.elim
      | some v =>
        rcases h with rfl|rfl
        · exact l.symm
        exact r.symm
    | some u =>
      cases v with
      | none =>
        rcases h with rfl|rfl
        · exact l
        exact r
      | some v => exact known u v h
  rcases lt_or_gt_of_ne ne with sorted|reverse
  · exact forward x y sorted inside left right
  exact forward y x reverse (inside.elim Or.inr Or.inl) right left

#print axioms close
end Erdos556External.Odd34FourTwinRoutes
