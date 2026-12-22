module
import all C12ReservedEarArm

/-! Christian Hissibini, private. Of the three count centers, only
the last can touch the reserved interior, and then only its middle
vertex when the reserved ear has length four. -/
namespace Erdos556External.C12ReservedEarContact

open RamseyC12 C12CliqueEar C12ReservedEarArm
set_option autoImplicit false

theorem only_middle_neighbor {n r k : Nat} {G : Graph n} {f : Fin r→Fin n}
    (once : Function.Injective f) (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) (large : 8≤r) (lo : 2≤k) (hi : k≤3)
    {I : Set (Fin n)} {reserved : Set (Fin r)}
    (B : Ear G f k (by omega))
    (hidden : ∀ j,B.interior j∈I) (clean : ∀ a,f a∉I)
    (first : B.start∈reserved) (last : B.finish∈reserved)
    (C : Conn G f I reserved) (long : 10≤C.walk.length)
    (i : Nat) (center : i=2 ∨ i=5 ∨ i=8)
    (j : Fin k) (edge : G.adj (C.walk.getVert i).val (B.interior j)=true) :
    i=8 ∧ k=3 ∧ j.val=1 := by
  have iLow : 2 ≤ i := by rcases center with rfl | rfl | rfl <;> omega
  have iHigh : i ≤ 8 := by rcases center with rfl | rfl | rfl <;> omega
  have startAvoid : j.val≠0 := by
    intro atStart
    have enter : G.adj (B.interior j) (f B.start)=true := by
      have eq : j=⟨0,by omega⟩ := Fin.ext atStart
      rw [eq,G.symm]
      exact B.enters
    let W : Arm G f I reserved 1 (by decide) := {
      path := fun _=>B.interior j
      distinct := by intro x y _;exact Fin.ext (by have hx:=x.isLt;have hy:=y.isLt;omega)
      interior := fun _=>hidden j
      target := B.start
      targetReserved := first
      edges := by intro x y next;have hx:=x.isLt;have hy:=y.isLt;omega
      leave := enter }
    exact no_early_arm once clique avoid C i (by omega) (by decide) W clean (by omega) (by omega) edge
  have endAvoid : j.val≠k-1 := by
    intro atEnd
    have leave : G.adj (B.interior j) (f B.finish)=true := by
      have eq : j=⟨k-1,by omega⟩ := Fin.ext atEnd
      rw [eq]
      exact B.leaves
    let W : Arm G f I reserved 1 (by decide) := {
      path := fun _=>B.interior j
      distinct := by intro x y _;exact Fin.ext (by have hx:=x.isLt;have hy:=y.isLt;omega)
      interior := fun _=>hidden j
      target := B.finish
      targetReserved := last
      edges := by intro x y next;have hx:=x.isLt;have hy:=y.isLt;omega
      leave := leave }
    exact no_early_arm once clique avoid C i (by omega) (by decide) W clean (by omega) (by omega) edge
  have shape : k=3 ∧ j.val=1 := by have bound:=j.isLt;omega
  refine ⟨?_,shape⟩
  by_contra earlier
  have longer : i ≤ 5 := by rcases center with rfl | rfl | rfl <;> omega
  let atStart : Fin k := ⟨0,by omega⟩
  let v (u : Fin 2) : Fin k := if u.val=0 then j else atStart
  have vOnce : Function.Injective v := by
    intro x y eq
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val=0 <;> by_cases y0 : y.val=0
    · exact Fin.ext (by omega)
    · have same : j=atStart := by simpa only [v,ite_eq_left x0,ite_eq_right y0] using eq
      exact (startAvoid (congrArg Fin.val same)).elim
    · have same : atStart=j := by simpa only [v,ite_eq_right x0,ite_eq_left y0] using eq
      exact (startAvoid (congrArg Fin.val same.symm)).elim
    exact Fin.ext (by omega)
  let W : Arm G f I reserved 2 (by decide) := {
    path := B.interior ∘ v
    distinct := B.distinct.comp vOnce
    interior := fun u=>hidden (v u)
    target := B.start
    targetReserved := first
    edges := by
      intro x y next
      have hx := x.isLt
      have hy := y.isLt
      have x0 : x.val=0 := by omega
      have y1 : y.val=1 := by omega
      change G.adj (B.interior (v x)) (B.interior (v y))=true
      simp only [v,ite_eq_left x0,ite_eq_right (by omega : y.val≠0)]
      rw [G.symm]
      exact B.steps atStart j (by exact shape.2)
    leave := by
      change G.adj (B.interior atStart) (f B.start)=true
      rw [G.symm]
      exact B.enters }
  exact no_early_arm once clique avoid C i (by omega) (by decide) W clean (by omega) (by omega) edge

#print axioms only_middle_neighbor

end Erdos556External.C12ReservedEarContact
