module
import all C8MarkedExterior
import all C8ExteriorCapEighteen

/-! Christian Hissibini, private. The auxiliary marked-vertex cap on the
actual exterior of a longest cycle. -/
namespace Erdos556External.C8LateMarkedBudget
open RamseyC9 ExteriorBlockReduction C8ExteriorProfile
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem bound {n : Nat} (G : Graph n) (mark : Fin n → Prop) (room : n+1≤18)
    (avoid : ¬ContainsExact G 8)
    (noJoin : ∀ a b,mark a → mark b → ¬Nonempty (G.SimplePath 6 a b)) :
    G.edgeCount+(List.finRange n).countP (fun i=>by classical exact decide (mark i))≤
      C8ExteriorCapEighteen.cap (n+1) := by
  rw [←C8MarkedExterior.volume G mark]
  exact C8ExteriorCapEighteen.graph (C8MarkedExterior.extend G mark)
    room (C8MarkedExterior.absent G mark avoid noJoin)

def level (m : Nat) : Nat := (m-5)/3+1

theorem actual {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 12≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8) (out : List (Fin n))
    (nd : out.Nodup) (room : out.length+1≤18) (away : ∀ x∈out,∀ i,x≠f i) :
    G.edgeCountIn out≤C8ExteriorCapEighteen.cap (out.length+1)-
      (normal (out.map (G.neighbourCountOn f))).countP (fun v=>decide (level m≤v)) := by
  classical
  let label (i : Fin out.length) : Fin n := out[i.val]
  let H := G.induced label
  let contact := G.neighbourCountOn f
  let mark (i : Fin out.length) : Prop := level m≤contact (label i)
  have injective : Function.Injective label :=
    fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
  have labelled : (List.finRange out.length).map label=out := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have avoids : ¬ContainsExact H 8 := fun h=>avoid (exact_cycle_of_induced G label injective h)
  have noJoin (u v : Fin out.length) (first : mark u) (last : mark v) :
      ¬Nonempty (H.SimplePath 6 u v) := by
    rintro ⟨P⟩
    let Q := P.liftInduced label injective
    have off (i : Fin 7) (j : Fin m) : Q.vertex i≠f j :=
      away _ (List.getElem_mem (l:=out) (P.vertex i).isLt) j
    have enough : m<2*level m+level m+(6-1) := by unfold level;omega
    have positive : 1≤level m := by unfold level;omega
    exact C8Order23Geometry.prohibit G f (by omega) once rim longest Q (by decide) (by omega)
      off first last ⟨positive,positive⟩ enough
  have paid := bound H mark room avoids noJoin
  have count : H.edgeCount=G.edgeCountIn out := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced,labelled]
  have marks : (List.finRange out.length).countP
      (fun i=>@decide (mark i) (Classical.propDecidable (mark i)))=
      (normal (out.map contact)).countP (fun v=>decide (level m≤v)) := by
    rw [(normal_perm _).countP_eq]
    calc
      _ = (((List.finRange out.length).map label).map contact).countP
          (fun v=>decide (level m≤v)) := by
        rw [List.map_map,List.countP_map]
        apply List.countP_congr
        intro i _
        simp only [decide_eq_true_eq,Function.comp_apply,mark]
      _ = _ := by rw [labelled]
  rw [count,marks] at paid
  exact Nat.le_sub_of_add_le paid

#print axioms actual
end Erdos556External.C8LateMarkedBudget
