module
public meta import Lean.PrivateName
import all C13StrongExteriorCap

/-! Christian Hissibini, private. With four distinct exterior
witnesses missing at most two red contacts, any three anchors contain
one with two red neighbours in the exterior red stable. -/
namespace Erdos556External.C13ExteriorMarking

open Erdos556 CommonNeighbourPools
set_option autoImplicit false

macro "markCountFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.CliqueForestRedPools name.getId))

theorem count {N : Nat} (colour : EdgeColouring N) (symm : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A S H : List (Fin N)) (aND : A.Nodup) (sND : S.Nodup) (hND : H.Nodup)
    (room : 4≤H.length) (sub : H⊆S)
    (blueCap : ∀ h∈H,(neighbours A colour blue h).length≤1)
    (greenCap : ∀ h∈H,(neighbours A colour green h).length≤1) :
    A.length-2≤(A.filter (fun x=>decide (2≤(neighbours S colour red x).length))).length := by
  classical
  let heavy (x : Fin N) : Bool := decide (2≤(neighbours S colour red x).length)
  let M := A.filter heavy
  let B := A.filter (fun x=> !heavy x)
  change A.length-2≤M.length
  by_contra! short
  have negBool (f : Fin N→Bool) : (fun x=>decide (¬f x=true))=(fun x=> !f x) := by
    funext x
    cases f x <;> decide
  have counted : A.length=M.length+B.length := by
    simpa only [M,B,List.countP_eq_length_filter,negBool] using
      List.length_eq_countP_add_countP heavy (l:=A)
  let T := B.take 3
  have tSize : T.length=3 := by simp [T,Nat.min_eq_left (show 3≤B.length by omega)]
  have tND : T.Nodup := (aND.filter _).take
  have tData (z : Fin N) (hz : z∈T) : z∈A ∧ (neighbours S colour red z).length≤1 := by
    have bad : z∈B := List.mem_of_mem_take hz
    have data : z∈A ∧ (neighbours S colour red z).length<2 := by simpa [B,heavy] using bad
    exact ⟨data.1,by omega⟩
  have someRed (h : Fin N) (hh : h∈H) : ∃ t∈T,colour h t=red := by
    by_contra! none
    have redZero := CliqueForestRedPools.no_green_count colour red T h none
    have cap (c : Fin 3) :
        (neighbours T colour c h).length≤(neighbours A colour c h).length := by
      apply (List.Nodup.length_le_of_subset (tND.filter _))
      intro z hz
      have info : z∈T ∧ colour h z=c := by simpa [neighbours] using hz
      simpa [neighbours] using And.intro (tData z info.1).1 info.2
    have paid := (markCountFact% Erdos556External.CliqueForestRedPools.degree_cover)
      colour red green blue rg rb gb T h
    have bCap := (cap blue).trans (blueCap h hh)
    have gCap := (cap green).trans (greenCap h hh)
    omega
  let pick (h : { h : Fin N // h∈H }) : { t : Fin N // t∈T } :=
    ⟨Classical.choose (someRed h.val h.property),(Classical.choose_spec (someRed h.val h.property)).1⟩
  have pickRed (h : { h : Fin N // h∈H }) : colour h.val (pick h).val=red :=
    (Classical.choose_spec (someRed h.val h.property)).2
  have single (t : Fin N) (ht : t∈T) (x y : Fin N) (hx : x∈S) (hy : y∈S)
      (rx : colour t x=red) (ry : colour t y=red) : x=y := by
    by_contra different
    let choices := neighbours S colour red t
    have included : ({x,y} : Finset (Fin N))⊆choices.toFinset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|other
      · exact List.mem_toFinset.mpr (by simp [choices,neighbours,hx,rx])
      obtain rfl := Finset.mem_singleton.mp other
      exact List.mem_toFinset.mpr (by simp [choices,neighbours,hy,ry])
    have size := Finset.card_le_card included
    have nd : choices.Nodup := sND.filter _
    rw [List.toFinset_card_of_nodup nd,show ({x,y} : Finset (Fin N)).card=2 by simp [different]] at size
    have cap := (tData t ht).2
    change choices.length≤1 at cap
    omega
  have injective : Function.Injective pick := by
    intro x y equal
    have same := congrArg Subtype.val equal
    apply Subtype.ext
    exact single (pick x).val (pick x).property x.val y.val (sub x.property) (sub y.property)
      ((symm _ _).trans (pickRed x)) ((symm _ _).trans (same.symm ▸ pickRed y))
  let Hset := H.toFinset
  let Tset := T.toFinset
  let func (x : Hset) : Tset :=
    let h : { h : Fin N // h∈H } := ⟨x.val,List.mem_toFinset.mp x.property⟩
    ⟨(pick h).val,List.mem_toFinset.mpr (pick h).property⟩
  have once : Function.Injective func := by
    intro x y same
    apply Subtype.ext
    let hx : { h : Fin N // h∈H } := ⟨x.val,List.mem_toFinset.mp x.property⟩
    let hy : { h : Fin N // h∈H } := ⟨y.val,List.mem_toFinset.mp y.property⟩
    have values : (pick hx).val=(pick hy).val := congrArg (fun z : Tset=>z.val) same
    have hit := injective (show pick hx=pick hy from Subtype.ext values)
    exact congrArg (fun z : { h : Fin N // h∈H }=>z.val) hit
  have sizes : Hset.card≤Tset.card := by simpa using Fintype.card_le_of_injective func once
  change H.toFinset.card≤T.toFinset.card at sizes
  rw [List.toFinset_card_of_nodup hND,List.toFinset_card_of_nodup tND] at sizes
  omega

#print axioms count
end Erdos556External.C13ExteriorMarking
