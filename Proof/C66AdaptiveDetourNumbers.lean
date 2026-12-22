module
import all Erdos556External.EvenAdaptiveDetourNumbers

/-! Private Erdős #556 collaboration under Christian Hissibini.
The adaptive detour checks at the reduced order margin. The
pointwise path certificates and their meaning are unchanged. -/
namespace Erdos556External.C66AdaptiveDetourNumbers

open EvenAdaptiveDetourNumbers
set_option autoImplicit false

structure OrderPlan (k s d links : Nat) where
  degree : k+6≤d
  density : s+23≤4*d
  linkFloor : 8≤links
  start : 16≤pathStart s d
  paths : ∀ p, pathStart s d≤p → p≤2*k-3 → PathPlan s d links p

def orderRow (k s d links : Nat) (threshold width : Nat → Nat) : Bool :=
  decide (k+6≤d ∧ s+23≤4*d ∧ 8≤links ∧ 16≤pathStart s d) &&
    (List.range (2*k-2-pathStart s d)).all fun i =>
      let p := pathStart s d+i
      pathRow s d links p (threshold p) (width p)

def order_row_sound {k s d links : Nat} {threshold width : Nat → Nat}
    (checked : orderRow k s d links threshold width=true) :
    OrderPlan k s d links := by
  unfold orderRow at checked
  obtain ⟨row, paths⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨degree, density, linkFloor, start⟩ := of_decide_eq_true row
  refine ⟨degree,density,linkFloor,start,?_⟩
  intro p lower upper
  have test := List.all_eq_true.mp paths (p-pathStart s d) (List.mem_range.mpr (by omega))
  dsimp only at test
  rw [show pathStart s d+(p-pathStart s d)=p by omega] at test
  exact path_row_sound test

#print axioms order_row_sound

end Erdos556External.C66AdaptiveDetourNumbers
