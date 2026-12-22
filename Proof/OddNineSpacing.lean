module
import all Erdos556External.EvenAdaptiveDepartures
import Mathlib.Data.Fintype.Sum

/-! Distances 8 and 9 form a cycle on each interval of length 17.
Two such intervals and eight pairs cover the fifty possible positions. -/
namespace Erdos556External.OddNineSpacing
open scoped Classical
set_option autoImplicit false

private def Near (a b : Fin 50) : Prop := a.val+8≤b.val ∧ b.val≤a.val+9

private def blockA (i : Fin 17) : Fin 50 := ⟨i.val,by omega⟩
private def blockB (i : Fin 17) : Fin 50 := ⟨17+i.val,by omega⟩
private def blockC (i : Fin 16) : Fin 50 := ⟨34+i.val,by omega⟩
private def members {n : Nat} (A : Finset (Fin 50)) (embed : Fin n → Fin 50) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>embed i∈A)

private theorem block_bound {n : Nat} {A : Finset (Fin 50)} {embed : Fin n → Fin 50}
    (turn : Fin n → Fin n) (injective : Function.Injective turn)
    (ab : ∀ i,Near (embed i) (embed (turn i)) ∨ Near (embed (turn i)) (embed i))
    (separated : ∀ a∈A,∀ b∈A,¬Near a b) : (members A embed).card≤n/2 := by
  let B := members A embed
  have complement : B.image turn ⊆ Bᶜ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_compl.mpr
    intro second
    have firstAt := (Finset.mem_filter.mp hi).2
    have secondAt := (Finset.mem_filter.mp second).2
    rcases ab i with forward | backward
    · exact separated _ firstAt _ secondAt forward
    exact separated _ secondAt _ firstAt backward
  have count := Finset.card_le_card complement
  rw [Finset.card_image_of_injective B injective,Finset.card_compl,Fintype.card_fin] at count
  change (members A embed).card≤n-(members A embed).card at count
  omega

private theorem boundA {A : Finset (Fin 50)} (sharp : ∀ a∈A,∀ b∈A,¬Near a b) :
    (members A blockA).card≤8 := by
  exact block_bound (fun i=>i+8) (by decide +kernel) (by unfold Near;decide +kernel) sharp

private theorem boundB {A : Finset (Fin 50)} (sharp : ∀ a∈A,∀ b∈A,¬Near a b) :
    (members A blockB).card≤8 := by
  exact block_bound (fun i=>i+8) (by decide +kernel) (by unfold Near;decide +kernel) sharp

private theorem boundC {A : Finset (Fin 50)} (sharp : ∀ a∈A,∀ b∈A,¬Near a b) :
    (members A blockC).card≤8 := by
  exact block_bound (fun i=>i+8) (by decide +kernel) (by unfold Near;decide +kernel) sharp

private theorem split (A : Finset (Fin 50)) :
    A.card≤(members A blockA).card+(members A blockB).card+(members A blockC).card := by
  let A0 := members A blockA
  let A1 := members A blockB
  let A2 := members A blockC
  let send : ↥A → Sum A0 (Sum A1 A2) := fun x =>
    if first : x.val.val<17 then
      .inl ⟨⟨x.val.val,first⟩,by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,x.property⟩⟩
    else if second : x.val.val<34 then
      .inr (.inl ⟨⟨x.val.val-17,by omega⟩,by
        apply Finset.mem_filter.mpr
        have same : blockB ⟨x.val.val-17,by omega⟩=x.val := Fin.ext (by dsimp [blockB];omega)
        exact ⟨Finset.mem_univ _,same.symm ▸ x.property⟩⟩)
    else
      .inr (.inr ⟨⟨x.val.val-34,by have bound:=x.val.isLt;omega⟩,by
        apply Finset.mem_filter.mpr
        have same : blockC ⟨x.val.val-34,by have bound:=x.val.isLt;omega⟩=x.val :=
          Fin.ext (by dsimp [blockC];omega)
        exact ⟨Finset.mem_univ _,same.symm ▸ x.property⟩⟩)
  let physical : Sum A0 (Sum A1 A2) → Fin 50 :=
    Sum.elim (fun i=>blockA i.val) (Sum.elim (fun i=>blockB i.val) (fun i=>blockC i.val))
  have agree (x : ↥A) : physical (send x)=x.val := by
    dsimp only [send]
    split_ifs <;> apply Fin.ext <;> dsimp [physical,blockA,blockB,blockC] <;> omega
  have injective : Function.Injective send := by
    intro x y same
    exact Subtype.ext ((agree x).symm.trans ((congrArg physical same).trans (agree y)))
  have counted := Fintype.card_le_of_injective send injective
  simp only [Fintype.card_sum,Fintype.card_coe,A0,A1,A2] at counted
  omega

theorem select {p : Nat} (bound : p≤49) (f : Fin 25 → Fin (p+1)) (once : Function.Injective f) :
    ∃ i j,(f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+9 := by
  let position : Fin 25 → Fin 50 := fun i=>⟨(f i).val,by have h:=(f i).isLt;omega⟩
  have positionInjective : Function.Injective position := by
    intro i j same
    exact once (Fin.ext (congrArg (fun k : Fin 50=>k.val) same))
  let A := Finset.univ.image position
  have size : A.card=25 := by simp [A,Finset.card_image_of_injective _ positionInjective]
  by_contra absent
  have sharp : ∀ a∈A,∀ b∈A,¬Near a b := by
    intro a inA b inB near
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp inB
    exact absent ⟨i,j,near.1,near.2⟩
  have a := boundA sharp
  have b := boundB sharp
  have c := boundC sharp
  have count := split A
  omega

#print axioms select
end Erdos556External.OddNineSpacing
