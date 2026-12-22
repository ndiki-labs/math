module
public meta import Lean.PrivateName
import all C13BridgeLayouts
import all C13F0Transport

/-! Christian Hissibini, private. Two exact 13-cycle layouts:
a complete cut with two red attachments, and two green cliques
with two witnesses. All labels are in the original colouring. -/
namespace Erdos556External.C13MixedBridgeLayouts

open Erdos556 C13BridgeLayouts
set_option autoImplicit false

macro "cutFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13F0Transport name.getId))

theorem select (D : Finset (Fin 49)) {n : Nat} (room : n≤D.card) :
    ∃ f : Fin n↪Fin 49,∀ i,f i∈D := by
  classical
  let e : Fin D.card ≃ ↥D := (finCongr (by rw [Fintype.card_coe])).trans (Fintype.equivFin _).symm
  let f (i : Fin n) : ↥D := e (Fin.castLE room i)
  exact ⟨⟨fun i=>(f i).val,fun i j eq=>Fin.ext (congrArg (fun j : Fin D.card=>j.val)
    (e.injective (Subtype.ext eq)))⟩,fun i=>(f i).property⟩

theorem selectPair (D : Finset (Fin 49)) {n : Nat} (atLeast : 2≤n) (room : n≤D.card)
    (x y : Fin 49) (hx : x∈D) (hy : y∈D) (ne : x≠y) :
    ∃ f : Fin n↪Fin 49,
      f ⟨0,by omega⟩=x ∧ f ⟨1,by omega⟩=y ∧ ∀ i,f i∈D := by
  classical
  let e : Fin D.card ≃ ↥D := (finCongr (by rw [Fintype.card_coe])).trans (Fintype.equivFin _).symm
  have diff : e.symm ⟨x,hx⟩≠e.symm ⟨y,hy⟩ :=
    fun eq=>ne (congrArg Subtype.val (e.symm.injective eq))
  obtain ⟨p,hp,hq⟩ := (cutFact% Erdos556External.C13F0Transport.endpoints)
    (show 2≤D.card by omega) (e.symm ⟨x,hx⟩) (e.symm ⟨y,hy⟩) diff
  let f (i : Fin n) : ↥D := e (p (Fin.castLE room i))
  refine ⟨⟨fun i=>(f i).val,fun i j eq=>Fin.ext (congrArg (fun j : Fin D.card=>j.val)
    (p.injective (e.injective (Subtype.ext eq))))⟩,?_,?_,fun i=>(f i).property⟩
  · change (e (p ⟨0,by omega⟩)).val=x
    rw [hp,e.apply_symm_apply]
  change (e (p ⟨1,by omega⟩)).val=y
  rw [hq,e.apply_symm_apply]

theorem selectFirst (D : Finset (Fin 49)) (size : 4≤D.card) (x : Fin 49) (hx : x∈D) :
    ∃ f : Fin 4↪Fin 49,f 0=x ∧ ∀ i,f i∈D := by
  classical
  have sub : ({x} : Finset (Fin 49))⊆D := Finset.singleton_subset_iff.mpr hx
  have fewer := Finset.card_sdiff_of_subset sub
  have nonempty : 0<(D\{x}).card := by simp at fewer;omega
  obtain ⟨y,hy⟩ := Finset.card_pos.mp nonempty
  obtain ⟨f,h,_,inside⟩ := selectPair D (by decide : 2≤4) size x y
    hx (Finset.mem_sdiff.mp hy).1 (fun eq=>(Finset.mem_sdiff.mp hy).2 (by simp [eq]))
  exact ⟨f,h,inside⟩

private def greenGood {a b : Nat} : Position a b 2→Position a b 2→Bool
  | .inl _,.inl _ | .inr (.inl _),.inr (.inl _) => true
  | .inl i,.inr (.inr w) | .inr (.inr w),.inl i => i.val==w.val
  | .inr (.inl i),.inr (.inr w) | .inr (.inr w),.inr (.inl i) => i.val==w.val
  | _,_ => false

private structure GreenLayout (a b : Nat) where
  order : Fin 13↪Position a b 2
  links : ∀ i,greenGood (order i) (order (next i))

private theorem greenLayout (a b : Nat) (ha : 4≤a) (hb : 4≤b) (sum : a+b=11) :
    Nonempty (GreenLayout a b) := by
  have split : (a=4 ∧ b=7) ∨ (a=5 ∧ b=6) ∨ (a=6 ∧ b=5) ∨ (a=7 ∧ b=4) := by omega
  rcases split with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨⟨⟨![first 0, first 2, first 3, first 1, bridge 1, second 1, second 2, second 3, second 4, second 5, second 6, second 0, bridge 0],by decide +kernel⟩,by decide +kernel⟩⟩
  · exact ⟨⟨⟨![first 0, first 2, first 3, first 4, first 1, bridge 1, second 1, second 2, second 3, second 4, second 5, second 0, bridge 0],by decide +kernel⟩,by decide +kernel⟩⟩
  · exact ⟨⟨⟨![first 0, first 2, first 3, first 4, first 5, first 1, bridge 1, second 1, second 2, second 3, second 4, second 0, bridge 0],by decide +kernel⟩,by decide +kernel⟩⟩
  · exact ⟨⟨⟨![first 0, first 2, first 3, first 4, first 5, first 6, first 1, bridge 1, second 1, second 2, second 3, second 0, bridge 0],by decide +kernel⟩,by decide +kernel⟩⟩

theorem greenCycle (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (green : Fin 3) {a b : Nat} (ha : 4≤a) (hb : 4≤b) (sum : a+b=11)
    (A : Fin a↪Fin 49) (B : Fin b↪Fin 49) (W : Fin 2↪Fin 49)
    (ab : ∀ i j,A i≠B j) (aw : ∀ i j,A i≠W j) (bw : ∀ i j,B i≠W j)
    (insideA : ∀ i j,i≠j → colour (A i) (A j)=green)
    (insideB : ∀ i j,i≠j → colour (B i) (B j)=green)
    (linkA : ∀ w : Fin 2,colour (W w) (A (Fin.castLE (show 2≤a by omega) w))=green)
    (linkB : ∀ w : Fin 2,colour (W w) (B (Fin.castLE (show 2≤b by omega) w))=green) :
    MonochromaticCycle 13 colour := by
  obtain ⟨L⟩ := greenLayout a b ha hb sum
  have aLink (i : Fin a) (w : Fin 2) (match_ : (i.val==w.val)=true) :
      colour (W w) (A i)=green := by
    have same : i=Fin.castLE (show 2≤a by omega) w := Fin.ext (beq_iff_eq.mp match_)
    rw [same]
    exact linkA w
  have bLink (i : Fin b) (w : Fin 2) (match_ : (i.val==w.val)=true) :
      colour (W w) (B i)=green := by
    have same : i=Fin.castLE (show 2≤b by omega) w := Fin.ext (beq_iff_eq.mp match_)
    rw [same]
    exact linkB w
  have legal : ∀ x y : Position a b 2,x≠y → greenGood x y → colour (label A B W x) (label A B W y)=green := by
    rintro (i|(i|i)) (j|(j|j)) ne edge
    · exact insideA i j (fun eq=>ne (congrArg first eq))
    · cases edge
    · exact (symm _ _).trans (aLink i j edge)
    · cases edge
    · exact insideB i j (fun eq=>ne (congrArg second eq))
    · exact (symm _ _).trans (bLink i j edge)
    · exact aLink j i edge
    · exact bLink j i edge
    cases edge
  exact ⟨label A B W∘L.order,(distinct A B W ab aw bw).comp L.order.injective,green,fun i=>
    legal _ _ (fun eq=>next_ne (by decide : 2≤13) i (L.order.injective eq)) (L.links i)⟩

private abbrev Slot := Position 4 4 4 ⊕ Fin 2
private def a (i : Fin 4) : Slot := .inl (first i)
private def b (i : Fin 4) : Slot := .inl (second i)
private def r (i : Fin 4) : Slot := .inl (bridge i)
private def w (i : Fin 2) : Slot := .inr i

private def redGood (opposite : Bool) : Slot→Slot→Bool
  | .inl (.inl _),.inl (.inr (.inl _)) | .inl (.inr (.inl _)),.inl (.inl _) => true
  | .inl (.inr (.inr _)),.inl (.inr (.inr _)) => true
  | .inl (.inr (.inr _)),.inr _ | .inr _,.inl (.inr (.inr _)) => true
  | .inl (.inl i),.inr j | .inr j,.inl (.inl i) => if opposite then i.val==0 && j.val==0 else i.val==j.val
  | .inl (.inr (.inl i)),.inr j | .inr j,.inl (.inr (.inl i)) => opposite && i.val==0 && j.val==1
  | _,_ => false

private def redOrder (opposite : Bool) : Fin 13→Slot :=
  if opposite then ![a 0,b 1,a 1,b 2,a 2,b 3,a 3,b 0,w 1,r 0,r 1,r 2,w 0]
  else ![a 0,b 0,a 2,b 1,a 3,b 2,a 1,w 1,r 0,r 1,r 2,r 3,w 0]

private theorem redCertified : ∀ side,
    Function.Injective (redOrder side) ∧ ∀ i,redGood side (redOrder side i) (redOrder side (next i)) := by
  decide +kernel

theorem redCycle (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (A B R : Fin 4↪Fin 49) (W : Fin 2↪Fin 49)
    (ab : ∀ i j,A i≠B j) (ar : ∀ i j,A i≠R j) (br : ∀ i j,B i≠R j)
    (aw : ∀ i j,A i≠W j) (bw : ∀ i j,B i≠W j) (rw_ : ∀ i j,R i≠W j)
    (cut : ∀ i j,colour (A i) (B j)=red)
    (inside : ∀ i j,i≠j→colour (R i) (R j)=red)
    (rW : ∀ i j,colour (W i) (R j)=red)
    (side : Bool) (start : colour (W 0) (A 0)=red)
    (last : colour (W 1) (if side then B 0 else A 1)=red) :
    MonochromaticCycle 13 colour := by
  let f : Slot→Fin 49 := Sum.elim (label A B R) W
  have injective : Function.Injective f := by
    rintro (x|i) (y|j) eq
    · exact congrArg Sum.inl (distinct A B R ab ar br eq)
    · rcases x with k|(k|k)
      · exact (aw k j eq).elim
      · exact (bw k j eq).elim
      exact (rw_ k j eq).elim
    · rcases y with k|(k|k)
      · exact (aw k i eq.symm).elim
      · exact (bw k i eq.symm).elim
      exact (rw_ k i eq.symm).elim
    exact congrArg Sum.inr (W.injective eq)
  have fromA (i : Fin 4) (j : Fin 2) (ok : redGood side (a i) (w j)) : colour (W j) (A i)=red := by
    cases side
    · have same : i=Fin.castLE (by decide : 2≤4) j := Fin.ext (beq_iff_eq.mp ok)
      have jCase : j=0 ∨ j=1 := by decide +revert +kernel
      rcases jCase with rfl|rfl
      · rwa [same]
      simpa [same] using last
    have eq : (i.val==0)=true ∧ (j.val==0)=true := by simpa only [redGood,a,w,first,ite_true,Bool.and_eq_true] using ok
    have i0 : i=0 := Fin.ext (beq_iff_eq.mp eq.1)
    have j0 : j=0 := Fin.ext (beq_iff_eq.mp eq.2)
    simpa [i0,j0] using start
  have fromB (i : Fin 4) (j : Fin 2) (ok : redGood side (b i) (w j)) : colour (W j) (B i)=red := by
    cases side
    · simp [redGood,b,w,second] at ok
    have eq : (i.val==0)=true ∧ (j.val==1)=true := by
      simpa [redGood,b,w,second] using ok
    have i0 : i=0 := Fin.ext (beq_iff_eq.mp eq.1)
    have j1 : j=1 := Fin.ext (beq_iff_eq.mp eq.2)
    simpa [i0,j1] using last
  have legal : ∀ x y : Slot,x≠y → redGood side x y → colour (f x) (f y)=red := by
    rintro ((i|(i|i))|i) ((j|(j|j))|j) ne edge
    · cases edge
    · exact cut i j
    · cases edge
    · exact (symm _ _).trans (fromA i j edge)
    · exact (symm _ _).trans (cut j i)
    · cases edge
    · cases edge
    · exact (symm _ _).trans (fromB i j edge)
    · cases edge
    · cases edge
    · exact inside i j (fun eq=>ne (congrArg r eq))
    · exact (symm _ _).trans (rW j i)
    · exact fromA j i edge
    · exact fromB j i edge
    · exact rW i j
    cases edge
  exact ⟨f∘redOrder side,injective.comp (redCertified side).1,red,fun i=>
    legal _ _ (fun eq=>next_ne (by decide : 2≤13) i ((redCertified side).1 eq)) ((redCertified side).2 i)⟩

#print axioms selectPair
#print axioms greenCycle
#print axioms redCycle
end Erdos556External.C13MixedBridgeLayouts
