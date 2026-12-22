module
import all C7NineEnd
import all C7OuterConditions
namespace Erdos556External.C7NinePack
open RamseyC9 ExteriorBlockReduction C7CoreSides C7CoreContacts C7OuterGift C7NoGift C7OuterLedger
open C7NineBasic C7NineCount C7NineEnd C7TenFinish C7OuterProfile C7CoreSecond C7OuterPressure
open C7CoreExpand C7OuterStructure
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
open scoped Classical
variable {G : Graph 25} {L R H A B : Set25}

theorem reduce (free : ¬ContainsExact G 7) (ng : NoGift G) (eq : H.card=7)
    (l : L.card=9) (r : R.card=9) (sl : Stable G L) (sr : Stable G R)
    (left : ∀ x∈H,x∉L) (right : ∀ x∈H,x∉R)
    (sep : ∀ x∈H,∀ a∈L,∀ b∈R,G.Adj x a→¬G.Adj x b)
    (cl : Shared G L H) (cr : Shared G R H) : False := by
  let K := H ∩ quiet G L
  let J := H ∩ quiet G R
  have sub : K⊆H := Finset.inter_subset_left
  have sub' : J⊆H := Finset.inter_subset_left
  have offK (x : Fin 25) (h : x∈H) : x∈K ↔ ∀ y∈L,¬G.Adj x y := by simp [K,h]
  have offJ (x : Fin 25) (h : x∈H) : x∈J ↔ ∀ y∈R,¬G.Adj x y := by simp [J,h]
  have cover (x : Fin 25) (h : x∈H) : x∈K ∨ x∈J := by
    rw [offK x h,offJ x h]
    by_cases a : ∃ y∈L,G.Adj x y
    · obtain ⟨y,hy,xy⟩ := a
      exact Or.inr (fun z hz=>sep x h y hy z hz xy)
    exact Or.inl (fun y hy xy=>a ⟨y,hy,xy⟩)
  have ck := forceClique ng l sl (K:=K) (fun x h=>left _ (sub h))
    (fun x h=>(offK _ (sub h)).mp h)
  have cj := forceClique ng r sr (K:=J) (fun x h=>right _ (sub' h))
    (fun x h=>(offJ _ (sub' h)).mp h)
  by_cases many : 4≤K.card
  · exact finish free ng eq r sr right sub many (ck many) sub' cover cj cr offJ
  have inc : H⊆K∪J := fun x h=>Finset.mem_union.mpr (cover x h)
  have := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  have room : 4≤J.card := by omega
  exact finish free ng eq l sl left sub' room (cj room) sub (fun x h=>(cover x h).symm) ck cl offK

theorem twin (w : Reserves G A B) (eq : (grow G B A).card=9) : Reserves G B A := by
  have size := w.reserve.2
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint w.disjoint] at size
  have l := w.small
  refine ⟨swapped w.base,by omega,by omega,by omega,by omega,?_,w.independent',w.independent,
    w.disjoint.symm,?_⟩
  · rw [Finset.union_comm]
    exact w.reserve
  intro z oz x hx y hy xz yz
  exact w.exclusive z (mirror oz) _ hy _ hx yz xz

theorem balanced (w : Reserves G A B) (free : ¬ContainsExact G 7)
    (ng : NoGift G) (dense : 100≤G.edgeCount) (eq : (grow G B A).card=9) : False := by
  have size := w.reserve.2
  rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint w.disjoint] at size
  have l := w.small
  have left : (grow G A B).card=9 := by omega
  have total : (Outer (grow G A B) (grow G B A)).card=7 := by
    unfold Outer
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint w.disjoint]
    omega
  refine reduce free ng total left eq w.independent w.independent'
    (fun x h=>(C7OuterPressure.outside h).1) (fun x h=>(C7OuterPressure.outside h).2) ?_ ?_ ?_
  · intro x hx a ha b hb xa xb
    exact w.exclusive x (C7OuterPressure.outside hx) a ha b hb (G.symmetric xa) (G.symmetric xb)
  · intro a ha b hb ab x hx y hy xa yb
    unfold Outer at ha hb
    rw [Finset.union_comm] at ha hb
    exact unique (twin w eq) free dense (Or.inr (by omega)) ha hb ab hx hy xa yb
  intro a ha b hb ab x hx y hy xa yb
  exact unique w free dense (Or.inr (by omega)) ha hb ab hx hy xa yb

#print axioms balanced
end Erdos556External.C7NinePack
