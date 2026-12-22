module
import all C13StabilityRecruitment

/-! Christian Hissibini, private. A contraction keeps every edge whose
endpoints survive. A controlled minimum-degree contraction lifts a low
degree set with one more vertex and one extra degree. -/
namespace Erdos556External.C13ContractionDegree

open SimpleGraph C13StabilityRecruitment
open C13ContractibleEdge (contracted)
set_option autoImplicit false

theorem retained {V : Type} [Fintype V] (G : SimpleGraph V) (x : V)
    (y z : ↥({x}ᶜ : Set V)) :
    (G.neighborSet z.val).ncard≤((contracted G x y).neighborSet z).ncard+1 := by
  classical
  let J := contracted G x y
  let N := G.neighborFinset z.val
  let M := J.neighborFinset z
  let source := N.erase x
  let f (v : ↥source) : ↥M := by
    have info := Finset.mem_erase.mp v.property
    have adj : G.Adj z.val v.val := (G.mem_neighborFinset _ _).mp info.2
    let w : ↥({x}ᶜ : Set V) := ⟨v.val,info.1⟩
    exact ⟨w,(J.mem_neighborFinset _ _).mpr ⟨fun same=>adj.ne (congrArg Subtype.val same),Or.inl adj⟩⟩
  have injective : Function.Injective f := fun _ _ same=>Subtype.ext (congrArg (fun v : ↥M=>v.val.val) same)
  have count := Fintype.card_le_of_injective f injective
  rw [Fintype.card_coe,Fintype.card_coe] at count
  have restored : N.card≤source.card+1 := by
    by_cases hx : x∈N
    · exact (Finset.card_erase_add_one hx).ge
    rw [show source=N from Finset.erase_eq_of_notMem hx]
    omega
  rw [Set.ncard_eq_toFinset_card',Set.ncard_eq_toFinset_card']
  exact restored.trans (Nat.add_le_add_right count 1)

theorem add_removed_to_low_set {V : Type} [Fintype V] (G : SimpleGraph V) (x : V)
    (y : ↥({x}ᶜ : Set V)) {r h : Nat} (positive : 0<r)
    (least : ∀ v,(G.neighborSet x).ncard≤(G.neighborSet v).ncard)
    (f : Fin r ↪ ↥({x}ᶜ : Set V))
    (low : ∀ i,((contracted G x y).neighborSet (f i)).ncard≤h) :
    ∃ g : Fin (r+1) ↪ V,∀ i,(G.neighborSet (g i)).ncard≤h+1 := by
  let v (i : Fin r) := (f i).val
  have retainedLow (i : Fin r) : (G.neighborSet (v i)).ncard≤h+1 :=
    (retained G x y (f i)).trans (Nat.add_le_add_right (low i) 1)
  have lowX := (least (v ⟨0,positive⟩)).trans (retainedLow ⟨0,positive⟩)
  let g : Fin (r+1) ↪ V :=
    ⟨fun i=>Fin.lastCases x v i,by
      intro i j same
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at same
          exact ((f j).property same.symm).elim
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_castSucc,Fin.lastCases_last] at same
          exact ((f i).property same).elim
        | cast j =>
          simp only [Fin.lastCases_castSucc] at same
          exact congrArg Fin.castSucc (f.injective (Subtype.ext same))⟩
  refine ⟨g,?_⟩
  intro i
  change (G.neighborSet (Fin.lastCases x v i)).ncard≤h+1
  induction i using Fin.lastCases with
  | last => simpa only [Fin.lastCases_last] using lowX
  | cast i => simpa only [Fin.lastCases_castSucc] using retainedLow i

#print axioms retained
#print axioms add_removed_to_low_set
end Erdos556External.C13ContractionDegree
