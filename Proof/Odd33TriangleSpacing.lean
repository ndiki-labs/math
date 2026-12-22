module
import all OddSelectExteriorRoutes

namespace Erdos556External.Odd33TriangleSpacing
set_option autoImplicit false

private def code {p : Nat} (bound : p≤37) (x : Fin (p+1)) : Fin 20 :=
  ⟨9*(x.val/18)+x.val%9, by
    have h := x.isLt
    by_cases high : 36≤x.val
    · have row : x.val/18=2 := by omega
      have col : x.val%9≤1 := by omega
      omega
    omega⟩

theorem select {p : Nat} (bound : p≤37) (f : Fin 21 → Fin (p+1)) (once : Function.Injective f) :
    ∃ i j,(f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+9 := by
  by_contra none
  have inj : Function.Injective (code bound ∘ f) := by
    intro i j same
    have eq := congrArg Fin.val same
    change 9*((f i).val/18)+(f i).val%9 = 9*((f j).val/18)+(f j).val%9 at eq
    have block : (f i).val/18 = (f j).val/18 := by omega
    have sub : (f i).val%9 = (f j).val%9 := by omega
    have choice : (f i).val=(f j).val ∨ (f i).val+9=(f j).val ∨ (f j).val+9=(f i).val := by omega
    rcases choice with equal | lt | gt
    · exact once (Fin.ext equal)
    · exact False.elim (none ⟨i,j,by omega,by omega⟩)
    exact False.elim (none ⟨j,i,by omega,by omega⟩)
  have bad := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin] at bad
  omega

#print axioms select
end Erdos556External.Odd33TriangleSpacing
