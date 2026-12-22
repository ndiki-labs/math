module
import all C13AugmentedWitnesses
import all C13BridgeLayouts

/-! Christian Hissibini, private. Count the four witness classes
for the two nuclei with equal internal colours. -/
namespace Erdos556External.C13AugmentedSameColour

open Erdos556 C13AugmentedKernel C13AugmentedWitnesses C13BridgeLayouts
open scoped BigOperators
set_option autoImplicit false

private theorem sumBounds (a b c d : Nat)
    (ab : 4≤a ∧ 5≤b ∧ 11≤a+b) (cd : 4≤c ∧ 5≤d ∧ 11≤c+d) :
    max 1 (12-a-c)+max 1 (12-a-d)+max 1 (12-b-c)+max 1 (12-b-d)≤7 := by
  omega

theorem excludes (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (outer inner : Fin 3) {a ax b bx : Finset (Fin 49)}
    (K : Nucleus colour symm outer inner a ax) (L : Nucleus colour symm outer inner b bx)
    (W : Finset (Fin 49)) (enough : 8≤W.card)
    (apart : Disjoint (a∪ax) (b∪bx)) (freshA : Disjoint W (a∪ax)) (freshB : Disjoint W (b∪bx))
    (paintA : ∀ w∈W,∀ x∈a,colour w x=outer ∨ colour w x=inner)
    (paintB : ∀ w∈W,∀ x∈b,colour w x=outer ∨ colour w x=inner)
    (no13 : ¬MonochromaticCycle 13 colour) : False := by
  classical
  let U := ↥(W : Set (Fin 49))
  have aChoose (w : U) : ∃ tag : Bool,∀ x∈clique K tag,colour w.val x=inner :=
    choose colour symm outer inner K w.val (Finset.disjoint_left.mp freshA w.property) (paintA w.val w.property) no13
  have bChoose (w : U) : ∃ tag : Bool,∀ x∈clique L tag,colour w.val x=inner :=
    choose colour symm outer inner L w.val (Finset.disjoint_left.mp freshB w.property) (paintB w.val w.property) no13
  let tag (w : U) := (Classical.choose (aChoose w),Classical.choose (bChoose w))
  let part (t : Bool × Bool) : Finset U := Finset.univ.filter (fun w=>tag w=t)
  have bound (t : Bool × Bool) :
      (part t).card≤max 1 (12-(clique K t.1).card-(clique L t.2).card) := by
    let A := clique K t.1
    let B := clique L t.2
    by_contra! big
    have aRange := card_range K t.1
    have bRange := card_range L t.2
    obtain ⟨Q⟩ := layout A.card B.card aRange.1 aRange.2 bRange.1 bRange.2
    have room : witnessCount A.card B.card≤(part t).card := by dsimp [witnessCount,A,B];omega
    obtain ⟨u,uSub,uCard⟩ := Finset.exists_subset_card_eq room
    let fA : Fin A.card ≃ ↥A := (finCongr (by rw [Fintype.card_coe])).trans (Fintype.equivFin _).symm
    let fB : Fin B.card ≃ ↥B := (finCongr (by rw [Fintype.card_coe])).trans (Fintype.equivFin _).symm
    let fW : Fin (witnessCount A.card B.card) ≃ ↥u := (finCongr (by rw [Fintype.card_coe,uCard])).trans (Fintype.equivFin _).symm
    let A' : Fin A.card ↪ Fin 49 := ⟨fun i=>(fA i).val,Subtype.val_injective.comp fA.injective⟩
    let B' : Fin B.card ↪ Fin 49 := ⟨fun i=>(fB i).val,Subtype.val_injective.comp fB.injective⟩
    let W' : Fin (witnessCount A.card B.card) ↪ Fin 49 :=
      ⟨fun i=>(fW i).val.val,Subtype.val_injective.comp (Subtype.val_injective.comp fW.injective)⟩
    have onA (i : Fin A.card) : A' i∈A := (fA i).property
    have onB (i : Fin B.card) : B' i∈B := (fB i).property
    have onW (i : Fin (witnessCount A.card B.card)) : W' i∈W := (fW i).val.property
    have aMain (i : Fin A.card) : A' i∈a∪ax :=
      Finset.mem_union_left _ (clique_subset K t.1 (onA i))
    have bMain (i : Fin B.card) : B' i∈b∪bx :=
      Finset.mem_union_left _ (clique_subset L t.2 (onB i))
    have labelled (i : Fin (witnessCount A.card B.card)) : tag (fW i).val=t :=
      (Finset.mem_filter.mp (uSub (fW i).property)).2
    apply no13 (exhibits Q colour symm inner A' B' W'
      (fun i j eq=>Finset.disjoint_left.mp apart (aMain i) (eq.symm ▸ bMain j))
      (fun i j eq=>Finset.disjoint_left.mp freshA (onW j) (eq ▸ aMain i))
      (fun i j eq=>Finset.disjoint_left.mp freshB (onW j) (eq ▸ bMain i))
      (fun i j ne=>inside K t.1 _ (onA i) _ (onA j) (fun eq=>ne (A'.injective eq)))
      (fun i j ne=>inside L t.2 _ (onB i) _ (onB j) (fun eq=>ne (B'.injective eq))) ?_ ?_)
    · intro i j
      apply Classical.choose_spec (aChoose (fW i).val) (A' j)
      have mark := congrArg Prod.fst (labelled i)
      change A' j∈clique K (tag (fW i).val).1
      rw [mark]
      exact onA j
    intro i j
    apply Classical.choose_spec (bChoose (fW i).val) (B' j)
    have mark := congrArg Prod.snd (labelled i)
    change B' j∈clique L (tag (fW i).val).2
    rw [mark]
    exact onB j
  have sum : (∑ t : Bool × Bool,(part t).card)=W.card := by
    have total := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset U) (Finset.univ : Finset (Bool×Bool)) tag
    simpa [part,U] using total
  have enumerate : (Finset.univ : Finset (Bool×Bool))={(false,false),(false,true),(true,false),(true,true)} := by decide +kernel
  rw [enumerate] at sum
  simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false,and_false,false_and,or_self,not_false_eq_true,Finset.sum_singleton] at sum
  have h00 := bound (false,false)
  have h01 := bound (false,true)
  have h10 := bound (true,false)
  have h11 := bound (true,true)
  change (part (false,false)).card≤max 1 (12-K.small.card-L.small.card) at h00
  change (part (false,true)).card≤max 1 (12-K.small.card-L.large.card) at h01
  change (part (true,false)).card≤max 1 (12-K.large.card-L.small.card) at h10
  change (part (true,true)).card≤max 1 (12-K.large.card-L.large.card) at h11
  have upper := sumBounds K.small.card K.large.card L.small.card L.large.card
    ⟨K.smallMin,K.largeMin,K.combined⟩ ⟨L.smallMin,L.largeMin,L.combined⟩
  omega

#print axioms excludes
end Erdos556External.C13AugmentedSameColour
