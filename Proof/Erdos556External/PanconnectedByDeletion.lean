module
import all Erdos556External.DiracActualCycle
import all Erdos556External.ActualCoreComponents
import all Erdos556External.SeparatorGeometry

/-! Christian Hissibini. Panconnectivity by deleting the prescribed
ends, recruiting a Hamilton cycle in the remainder, and aligning
the two real neighbourhoods by an exact cyclic shift. -/
namespace Erdos556External.PanconnectedByDeletion

open SimpleGraph RamseyC9 LayerRoutes Erdos556.OddWindows
open Erdos556External.ActualOddBase SeparatorGeometry
set_option autoImplicit false
universe u

private theorem shifted_end_contacts {V : Type u} [Fintype V] (G : SimpleGraph V)
    {x y : V} {m d : Nat} (inRange : d<m)
    (cycle : Fin m ≃ ↥({x,y}ᶜ : Set V))
    (many : m+2<TwoPathExtension.degree G.Adj x+TwoPathExtension.degree G.Adj y) :
    ∃ i,G.Adj x (cycle i).val ∧ G.Adj y (cycle (cycleStep i d)).val := by
  classical
  let D : Set V := {x,y}
  let L := {w : V // G.Adj x w}
  let R := {w : V // G.Adj y w}
  have lostL (w : L) (lost : w.val∈D) : w.val=y := by
    have actual : w.val=x ∨ w.val=y := by simpa only [D,Set.mem_insert_iff,Set.mem_singleton_iff] using lost
    exact actual.resolve_left (fun h => G.irrefl (h ▸ w.property))
  have lostR (w : R) (lost : w.val∈D) : w.val=x := by
    have actual : w.val=x ∨ w.val=y := by simpa only [D,Set.mem_insert_iff,Set.mem_singleton_iff] using lost
    exact actual.resolve_right (fun h => G.irrefl (h ▸ w.property))
  have shifted : Function.Injective (fun i : Fin m => cycleStep i d) := by
    simpa only [cycleStep,Nat.add_comm] using (cycleRotation_injective (⟨d,inRange⟩ : Fin m))
  by_contra absent
  let leftCode (w : L) : Fin m⊕Bool :=
    if outside : w.val∉D then .inl (cycleStep (cycle.symm ⟨w.val,outside⟩) d) else .inr false
  let rightCode (w : R) : Fin m⊕Bool :=
    if outside : w.val∉D then .inl (cycle.symm ⟨w.val,outside⟩) else .inr true
  have onceL : Function.Injective leftCode := by
    intro a b equal
    unfold leftCode at equal
    split at equal <;> split at equal
    · exact Subtype.ext (congrArg (fun z : ↥(({x,y} : Set V)ᶜ) => z.val) (cycle.symm.injective (shifted (Sum.inl.inj equal))))
    · cases equal
    · cases equal
    · exact Subtype.ext ((lostL a (by tauto)).trans (lostL b (by tauto)).symm)
  have onceR : Function.Injective rightCode := by
    intro a b equal
    unfold rightCode at equal
    split at equal <;> split at equal
    · exact Subtype.ext (congrArg (fun z : ↥(({x,y} : Set V)ᶜ) => z.val) (cycle.symm.injective (Sum.inl.inj equal)))
    · cases equal
    · cases equal
    · exact Subtype.ext ((lostR a (by tauto)).trans (lostR b (by tauto)).symm)
  have apart (a : L) (b : R) : leftCode a≠rightCode b := by
    intro equal
    unfold leftCode rightCode at equal
    split at equal <;> split at equal
    next outA outB =>
      let i := cycle.symm ⟨a.val,outA⟩
      have positions : cycleStep i d=cycle.symm ⟨b.val,outB⟩ := Sum.inl.inj equal
      have first : G.Adj x (cycle i).val := by simpa only [i,Equiv.apply_symm_apply] using a.property
      have last : G.Adj y (cycle (cycleStep i d)).val := by
        simpa only [positions,Equiv.apply_symm_apply] using b.property
      exact absent ⟨i,first,last⟩
    all_goals cases equal
  let total : L⊕R → Fin m⊕Bool := Sum.elim leftCode rightCode
  have injective : Function.Injective total := by
    rintro (a|b) (a'|b') same
    · exact congrArg Sum.inl (onceL same)
    · exact False.elim (apart a b' same)
    · exact False.elim (apart a' b same.symm)
    · exact congrArg Sum.inr (onceR same)
  have count := Fintype.card_le_of_injective total injective
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_bool] at count
  change TwoPathExtension.degree G.Adj x+TwoPathExtension.degree G.Adj y≤m+2 at count
  omega

/-- Every length from two to order minus one between prescribed
distinct ends under the minimum-degree panconnectivity condition. -/
theorem prescribed_path {V : Type u} [Fintype V] (G : SimpleGraph V)
    (stock : 5≤Fintype.card V)
    (dense : ∀ v,Fintype.card V+2≤2*TwoPathExtension.degree G.Adj v)
    {x y : V} (different : x≠y) {q : Nat} (lower : 2≤q) (upper : q<Fintype.card V) :
    Nonempty (ComponentPath G q x y) := by
  classical
  let D : Set V := {x,y}
  let J := G.induce Dᶜ
  let m := Fintype.card ↥(Dᶜ)
  have sizeD : D.ncard=2 := Set.ncard_pair different
  have size : m+2=Fintype.card V := by
    have total : Nat.card ↥(Dᶜ)+2=Nat.card V := by
      simpa only [←Nat.card_eq_fintype_card,sizeD] using ActualCoreComponents.complement_order D
    simpa only [m,Nat.card_eq_fintype_card] using total
  have inner (v : ↥(Dᶜ)) : m≤2*TwoPathExtension.degree J.Adj v := by
    have cut := ActualCoreComponents.degree_after_deletion G D v
    rw [sizeD] at cut
    have exactCut : TwoPathExtension.degree G.Adj v.val≤TwoPathExtension.degree J.Adj v+2 := by
      simpa only [TwoPathExtension.degree,←Nat.card_eq_fintype_card,J] using cut
    have main := dense v.val
    omega
  obtain ⟨cyclic,once,rim⟩ := DiracActualCycle.hamiltonian J (by omega) inner
  let label := Fintype.equivFin ↥(Dᶜ)
  let cycle : Fin m ≃ ↥(Dᶜ) :=
    (Equiv.ofBijective cyclic ⟨once,Finite.surjective_of_injective once⟩).trans label.symm
  let d := q-2
  have room : d<m := by dsimp only [d];omega
  have totals := shifted_end_contacts G room cycle (by have a := dense x;have b := dense y;omega)
  obtain ⟨i,first,last⟩ := totals
  let arc := (labelled J).path_along_cycle cyclic once rim i (l := d) room
  let r : Path G.Adj (d+1) :=
    ⟨fun j => (label.symm (arc.vertex j)).val,
      fun _ _ equal => arc.injective (label.symm.injective (Subtype.ext equal)),arc.consecutive⟩
  let pool := List.ofFn r.vertex
  let route : Route G.Adj pool d (cycle i).val (cycle (cycleStep i d)).val :=
    ⟨r,congrArg (fun w => (label.symm w).val) arc.first,rfl,fun j => List.mem_ofFn.2 ⟨j,rfl⟩⟩
  have outside {w : V} (present : w∈pool) : w∉D := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.1 present
    exact (label.symm (arc.vertex j)).property
  have xIn : x∈D := by simp [D]
  have yIn : y∈D := by simp [D]
  obtain ⟨joined⟩ := attach_two_ends route x y (fun w => outside w xIn) (fun w => outside w yIn)
    different first last.symm
  have final : d+2=q := by dsimp only [d];omega
  exact final ▸ ⟨⟨joined.path,joined.starts,joined.ends⟩⟩

#check prescribed_path
#print axioms prescribed_path

end Erdos556External.PanconnectedByDeletion
