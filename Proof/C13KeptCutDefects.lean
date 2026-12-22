module
public meta import Lean.PrivateName
import all C13SixGoodCut
import all C13DefectPacking

/-! A defect can pay for rejected vertices on both shores only
inside the rectangle of rejected rows and columns. -/
namespace Erdos556External.C13KeptCutDefects

open RamseyC12 C13CliqueTenRowLedger C13SixGoodCut
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false

macro "keptDefects%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DefectPacking name.getId))
macro "keptRows%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixGoodCut name.getId))

private noncomputable abbrev missing {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :=
  (keptDefects% Erdos556External.C13DefectPacking.missingPairs) (relation G) A B

private theorem tag {n : Nat} {G : Graph n} {A B : Finset (Fin n)} {x y : Fin n} :
    (x,y)∈missing G A B ↔ x∈A ∧ y∈B ∧ ¬(relation G).Adj x y :=
  (keptDefects% Erdos556External.C13DefectPacking.pair_spec)

private theorem rows {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    (missing G A B).card=∑ x∈A,defect G B x := by
  classical
  change ((A×ˢB).filter (fun p=>¬(relation G).Adj p.1 p.2)).card=_
  simp only [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_filter]
  have split := Finset.card_filter_add_card_filter_not (s:=B) (fun y=>G.adj x y=true)
  change (row G B x).card+(B.filter (fun y=>¬G.adj x y=true)).card=B.card at split
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have masks : (B.filter (fun y=>¬(relation G).Adj (x,y).1 (x,y).2))=
      B.filter (fun y=>¬G.adj x y=true) := by
    ext j
    simp only [Finset.mem_filter]
    rfl
  rw [masks]
  unfold defect
  omega

private theorem columns {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    (missing G A B).card=∑ y∈B,defect G A y := by
  classical
  have same : (missing G A B).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding=missing G B A := by
    ext p
    obtain ⟨x,y⟩ := p
    constructor
    · intro found
      obtain ⟨⟨u,v⟩,edge,hit⟩ := Finset.mem_map.mp found
      change (v,u)=(x,y) at hit
      cases hit
      obtain ⟨atA,atB,none⟩ := tag.mp edge
      exact tag.mpr ⟨atB,atA,fun h=>none ((relation G).symmetric h)⟩
    intro found
    obtain ⟨atB,atA,none⟩ := tag.mp found
    exact Finset.mem_map.mpr ⟨(y,x),tag.mpr ⟨atA,atB,fun h=>none ((relation G).symmetric h)⟩,rfl⟩
  calc
    (missing G A B).card = ((missing G A B).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding).card :=
      (Finset.card_map _).symm
    _ = (missing G B A).card := congrArg Finset.card same
    _ = ∑ y∈B,defect G A y := rows G B A

theorem paid {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (t : Nat) :
    let x := A.card-(kept G A B t).card
    let y := B.card-(kept G B A t).card
    (t+1)*(x+y)≤totalDefect G A B+x*y := by
  classical
  let L := A\kept G A B t
  let R := B\kept G B A t
  have lS : L⊆A := Finset.sdiff_subset
  have rS : R⊆B := Finset.sdiff_subset
  have fits : missing G L B∪missing G A R⊆missing G A B := by
    rintro ⟨u,v⟩ hv
    rcases Finset.mem_union.mp hv with left|right
    · obtain ⟨hu,hv,edge⟩ := tag.mp left
      exact tag.mpr ⟨lS hu,hv,edge⟩
    · obtain ⟨hu,hv,edge⟩ := tag.mp right
      exact tag.mpr ⟨hu,rS hv,edge⟩
  have shared : missing G L B∩missing G A R⊆L×ˢR := by
    rintro ⟨x,y⟩ h
    obtain ⟨l,r⟩ := Finset.mem_inter.mp h
    exact Finset.mem_product.mpr ⟨(tag.mp l).1,(tag.mp r).2.1⟩
  have cap := Finset.card_le_card fits
  have rect := Finset.card_le_card shared
  rw [Finset.card_product] at rect
  have counted := Finset.card_union_add_card_inter (missing G L B) (missing G A R)
  rw [rows G L B,columns G A R] at counted
  rw [rows G A B] at cap
  have sum := (keptRows% Erdos556External.C13SixGoodCut.defect_sum) G A B
  have all : (∑ x∈A,defect G B x)=totalDefect G A B := by unfold totalDefect;omega
  have debit (A B : Finset (Fin n)) :
      (t+1)*(A\kept G A B t).card≤∑ x∈A\kept G A B t,defect G B x := by
    have each (x : Fin n) (hx : x∈A\kept G A B t) : t+1≤defect G B x := by
      obtain ⟨on,notKept⟩ := Finset.mem_sdiff.mp hx
      by_contra! low
      exact notKept (Finset.mem_filter.mpr ⟨on,by omega⟩)
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] using Finset.sum_le_sum each
  have left := debit A B
  have right := debit B A
  change (t+1)*L.card≤∑ x∈L,defect G B x at left
  change (t+1)*R.card≤∑ y∈R,defect G A y at right
  have add := (Nat.add_le_add left right)
  rw [←Nat.mul_add] at add
  have lSize := Finset.card_sdiff_of_subset (Finset.filter_subset _ _ : kept G A B t⊆A)
  have rSize := Finset.card_sdiff_of_subset (Finset.filter_subset _ _ : kept G B A t⊆B)
  change L.card=A.card-(kept G A B t).card at lSize
  change R.card=B.card-(kept G B A t).card at rSize
  dsimp only
  rw [←lSize,←rSize]
  omega

#print axioms paid
end Erdos556External.C13KeptCutDefects
