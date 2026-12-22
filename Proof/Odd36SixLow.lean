module
import all Odd36SixLowSpecial
import all Odd37SixDetourThreeContacts

namespace Erdos556External.Odd36SixLow
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36SixLowOrdinary
open scoped Classical
set_option autoImplicit false
universe u

theorem exclude_left {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b.val≠c.val)
    (i j : Fin 7) (gap : i.val+1 < j.val ∧ j.val≤3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (bCap : contacts Q b.val.val≤3) (cCap : contacts Q c.val.val≤3)
    (heavy : 15<contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex 1)+
      contacts Q (Q.vertex 2)) : False := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
  have noNear (w : Exterior P Q apart) (x y : Fin 7)
      (hitX : G.Adj (Q.vertex x) w.val.val) (hitY : G.Adj (Q.vertex y) w.val.val) :
      x.val+1≠y.val := by
    intro step
    exact noLift (CommonNeighborExtension.consecutive symmetric T w.val w.property x y step hitX.symm hitY.symm)
  have third (w : Exterior P Q apart) (high : 3≤contacts Q w.val.val)
      (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) :
      ∃ k,Odd37ThreeContactsOrder.Third i j k ∧ G.Adj (Q.vertex k) w.val.val := by
    let S := (Finset.univ : Finset (Fin 7)).filter (fun x=>G.Adj w.val.val (Q.vertex x))
    have size : 3≤S.card := by rw [show S.card=contacts Q w.val.val from (Fintype.card_subtype _).symm];exact high
    let A : Finset (Fin 7) := {i,j}
    have atMost : A.card≤2 := by
      by_cases same : i=j <;> simp [A,same]
    have out : ∃ k∈S,k∉A := by
      by_contra! sub
      have cap := Finset.card_le_card (show S⊆A from sub)
      omega
    obtain ⟨k,kS,free⟩ := out
    have wk : G.Adj (Q.vertex k) w.val.val := (Finset.mem_filter.mp kS).2.symm
    have ki : k≠i := fun eq=>free (Finset.mem_insert.mpr (.inl eq))
    have kj : k≠j := fun eq=>free (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq)))
    exact ⟨k,⟨ki,noNear w k i wk wi,noNear w i k wi wk,kj,noNear w k j wk wj,noNear w j k wj wk⟩,wk⟩
  have endpoints : ∃ k : Fin 3,i=(chooseEnds k).1 ∧ j=(chooseEnds k).2 := by
    have shape : (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=1 ∧ j=3) := by
      obtain ⟨l,r⟩ := gap
      omega
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨0,rfl,rfl⟩
    · exact ⟨1,rfl,rfl⟩
    exact ⟨2,rfl,rfl⟩
  obtain ⟨pair,rfl,rfl⟩ := endpoints
  have bill := size G Q
  have finite : (Missing G Q).card≤2 := by omega
  have attempt (w : Exterior P Q apart) (fast : 3≤contacts Q w.val.val)
      (wi : G.Adj (Q.vertex (chooseEnds pair).1) w.val.val)
      (wj : G.Adj (Q.vertex (chooseEnds pair).2) w.val.val) :
      ∃ k : Fin 7, G.Adj (Q.vertex k) w.val.val ∧ Border (Missing G Q) pair (some k) := by
    obtain ⟨k,valid,wk⟩ := third w fast wi wj
    have ok : thirdOK pair (some k)=true := by exact decide_eq_true valid
    have result := extend_or_border G P Q apart w pair (some k) wi wj
      (fun j eq=>by cases eq;exact wk) ok finite (fun eq=>by cases eq)
    exact ⟨k,wk,result.resolve_left detour⟩
  by_cases bHigh : 3≤contacts Q b.val.val
  · obtain ⟨k,bk,profile,pairZero,thirdB⟩ := attempt b bHigh bi bj
    have count : ({6,8} : Finset (Fin 16)).card=2 := by decide
    rw [profile,count] at bill
    have cHigh : 3≤contacts Q c.val.val := by omega
    obtain ⟨l,cl,_,_,thirdC⟩ := attempt c cHigh ci cj
    subst pair
    have bShape : ∃ a : Bool, k=Odd36SixLowSpecialOrders.third a := by
      rcases thirdB with left|right
      · exact ⟨false,Option.some.inj left⟩
      exact ⟨true,Option.some.inj right⟩
    have cShape : ∃ a : Bool, l=Odd36SixLowSpecialOrders.third a := by
      rcases thirdC with left|right
      · exact ⟨false,Option.some.inj left⟩
      exact ⟨true,Option.some.inj right⟩
    obtain ⟨u,rfl⟩ := bShape
    obtain ⟨v,rfl⟩ := cShape
    exact Odd36SixLowSpecial.exclude G minimum margin P Q apart standard detour b c
      (fun same=>different (congrArg Subtype.val same)) u v profile bi bj bk ci cj cl bCap cCap
  by_cases cHigh : 3≤contacts Q c.val.val
  · obtain ⟨k,_,profile,_,_⟩ := attempt c cHigh ci cj
    have count : ({6,8} : Finset (Fin 16)).card=2 := by decide
    rw [profile,count] at bill
    omega
  have empty : Missing G Q=∅ := Finset.card_eq_zero.mp (by omega)
  have result := extend_or_border G P Q apart b pair none bi bj
    (fun _ eq=>by cases eq) rfl finite (fun _=>empty)
  rcases result.resolve_left detour with ⟨_,_,bad⟩
  rcases bad with h|h <;> cases h

theorem exclude_right {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b.val≠c.val)
    (i j : Fin 7) (gap : 3 ≤ i.val ∧ i.val+1 < j.val)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (bCap : contacts Q b.val.val≤3) (cCap : contacts Q c.val.val≤3)
    (heavy : 15<contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex 4)+
      contacts Q (Q.vertex 5)) : False := by
  let symm : ∀ x y,G.Adj x y→G.Adj y x := fun _ _ h=>h.symm
  let reverse (j : Fin 7) : Fin 7 := ⟨6-j.val,by omega⟩
  let R : Path G.Adj 7 := PathExtension.reversed symm Q
  have apartR (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠R.vertex j := apart i (reverse j)
  let bR : Exterior P R apartR := ⟨b.val,fun j=>b.property (reverse j)⟩
  let cR : Exterior P R apartR := ⟨c.val,fun j=>c.property (reverse j)⟩
  have rCapB : contacts R bR.val.val≤3 := by
    change contacts (PathExtension.reversed symm Q) b.val.val≤3
    rwa [PathExtension.contacts_reversed]
  have rCapC : contacts R cR.val.val≤3 := by
    change contacts (PathExtension.reversed symm Q) c.val.val≤3
    rwa [PathExtension.contacts_reversed]
  have rPay : 15<contacts R bR.val.val+contacts R cR.val.val+
      contacts R (R.vertex 1)+contacts R (R.vertex 2) := by
    change 15<contacts (PathExtension.reversed symm Q) b.val.val+
      contacts (PathExtension.reversed symm Q) c.val.val+
      contacts (PathExtension.reversed symm Q) (Q.vertex 5)+
      contacts (PathExtension.reversed symm Q) (Q.vertex 4)
    simp only [PathExtension.contacts_reversed]
    omega
  have restored (x : Fin 7) : R.vertex (reverse x)=Q.vertex x := by
    change Q.vertex (reverse (reverse x))=Q.vertex x
    congr 1
    apply Fin.ext
    change 6-(6-x.val)=x.val
    omega
  have rGap : (reverse j).val+1 < (reverse i).val ∧ (reverse i).val≤3 := by
    obtain ⟨low,far⟩ := gap
    dsimp [reverse]
    omega
  have none : ¬OutsideExtension P R := by
    rintro ⟨d,lo,hi,W,start,finish,away⟩
    apply detour
    refine ⟨d,lo,hi,PathExtension.reversed symm W,?_,?_,?_⟩
    · have index : (⟨6+d-0,by omega⟩ : Fin (6+d+1))=⟨6+d,by omega⟩ :=
        Fin.ext (Nat.sub_zero _)
      change W.vertex ⟨6+d-0,by omega⟩=Q.vertex 0
      rw [index]
      exact finish.trans (show R.vertex ⟨6,by decide⟩=Q.vertex 0 from rfl)
    · have index : (⟨6+d-(6+d),by omega⟩ : Fin (6+d+1))=⟨0,by omega⟩ :=
        Fin.ext (Nat.sub_self _)
      change W.vertex ⟨6+d-(6+d),by omega⟩=Q.vertex 6
      rw [index]
      exact start.trans (show R.vertex ⟨0,by decide⟩=Q.vertex 6 from rfl)
    intro a x
    exact away a ⟨6+d-x.val,by omega⟩
  exact exclude_left G minimum margin P R apartR standard none bR cR different (reverse j) (reverse i) rGap
    ((restored j).symm ▸ bj) ((restored i).symm ▸ bi)
    ((restored j).symm ▸ cj) ((restored i).symm ▸ ci) rCapB rCapC rPay

#print axioms exclude_left
#print axioms exclude_right
end Erdos556External.Odd36SixLow
