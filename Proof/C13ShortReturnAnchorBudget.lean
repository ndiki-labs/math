module
public meta import Lean.PrivateName
import all C13Order45MaxChord
import all C13Order45MarkedSlotFee

/-! Christian Hissibini, private. Bound the actual core contacts
using only subsets of the positions free of both prescribed ends. -/
namespace Erdos556External.C13ShortReturnAnchorBudget

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13PartitionEdgeLedger (directed)
open C13Order45AnchorProfile (Chord Position active sameAnchor fee)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def links (t p : Nat) (chord : Option (Nat × Nat)) (i j : Nat) : Bool :=
  (C13Order45MarkedSlotFee.lengthsAt chord i j).any (fun d=>decide (t≤d ∧ d<p))

def eligible (t p : Nat) (chord : Option (Nat × Nat)) : Finset Nat :=
  (Finset.range (p+1)).filter (fun i => links t p chord i 0=false ∧ links t p chord i p=false)

def neighbours (t p : Nat) (chord : Option (Nat × Nat)) (F : Finset Nat) : Finset Nat :=
  (Finset.range (p+1)).filter (fun j => ∃ i∈F,links t p chord i j=true)

def charge (k t p : Nat) (chord : Option (Nat × Nat)) : Nat :=
  ((eligible t p chord).powerset.filter (fun F =>
    ∀ i∈F,∀ j∈F,links t p chord i j=false)).sup (fun F : Finset Nat =>
      p+1-(neighbours t p chord F).card+(k-2)*F.card)

macro "anchorEnd%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order45MarkedSlotFee name.getId))

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (C : Option (Chord T)) :
    directed G (pathSet T) (cliqueSet T.vertices)≤
      charge (clique T.a) (threshold T.a) T.route.length (C.map (fun c=>(c.a.val,c.b.val))) := by
  classical
  let Q := C.map (fun c=>(c.a.val,c.b.val))
  let t := threshold T.a
  let p := T.route.length
  let k := clique T.a
  let A := active T
  let B := A.filter (fun i => ¬∃ j∈A,sameAnchor C i j=true)
  let F := B.image Fin.val
  let I := A.image Fin.val
  have proj (i j : Position T) : sameAnchor C i j=links t p Q i.val j.val := by cases C <;> rfl
  have first : (0 : Position T)∈A :=
    (anchorEnd% Erdos556External.C13Order45MarkedSlotFee.activeFirst) T
  have last : Fin.last p∈A :=
    (anchorEnd% Erdos556External.C13Order45MarkedSlotFee.activeLast) T
  have nonempty : A.Nonempty := ⟨0,first⟩
  have sub : F⊆eligible t p Q := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    have blocked := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr x.isLt,?_⟩
    constructor
    · apply Bool.eq_false_of_ne_true
      intro hit
      exact blocked ⟨0,first,(proj x 0).trans hit⟩
    apply Bool.eq_false_of_ne_true
    intro hit
    exact blocked ⟨Fin.last p,last,(proj x (Fin.last p)).trans hit⟩
  have imageB : F.card=B.card := Finset.card_image_of_injective _ Fin.val_injective
  have imageA : I.card=A.card := Finset.card_image_of_injective _ Fin.val_injective
  have apart : Disjoint (neighbours t p Q F) I := by
    apply Finset.disjoint_left.mpr
    intro j hj jA
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp jA
    obtain ⟨x,hx,hxy⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hz).2 ⟨y,hy,(proj z y).trans hxy⟩
  have stock : (neighbours t p Q F).card+I.card≤p+1 := by
    have union : neighbours t p Q F∪I⊆Finset.range (p+1) := by
      apply Finset.union_subset (Finset.filter_subset _ _)
      intro y hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr x.isLt
    have bound := Finset.card_le_card union
    rwa [Finset.card_union_of_disjoint apart,Finset.card_range] at bound
  have independent : ∀ i∈F,∀ j∈F,links t p Q i j=false := by
    intro i hi j hj
    apply Bool.eq_false_of_ne_true
    intro pair
    exact Finset.disjoint_left.mp apart
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (sub hj)).1,i,hi,pair⟩)
      (Finset.mem_image.mpr (by
        obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hj
        exact ⟨x,(Finset.mem_filter.mp hx).1,eq⟩))
  have cost (i : Position T) (hi : i∈A) :
      fee C A i=1+(if i∈B then k-2 else 0) := by
    have enough : 2≤k := (by decide : ∀ a : Fin 3,2≤clique a) T.a
    unfold fee
    by_cases isolated : i∈B
    · have no := (Finset.mem_filter.mp isolated).2
      rw [if_pos isolated,if_neg (fun h=>no h.2)]
      change k-1=1+(k-2)
      omega
    have found : ∃ j∈A,sameAnchor C i j=true := by
      by_contra no
      exact isolated (Finset.mem_filter.mpr ⟨hi,no⟩)
    rw [if_neg isolated,if_pos ⟨nonempty,found⟩,Nat.add_zero]
  have priced : (∑ i∈A,fee C A i)=A.card+(k-2)*B.card := by
    rw [Finset.sum_congr rfl cost,Finset.sum_add_distrib,←Finset.sum_filter]
    have own : A.filter (·∈B)=B := by
      ext i
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
    rw [own,Finset.sum_const,Finset.sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,
      Nat.mul_comm B.card (k-2)]
  apply (C13Order45AnchorProfile.cliqueContacts T C).trans
  change (∑ i∈A,fee C A i)≤charge k t p Q
  rw [priced,←imageA,←imageB]
  apply le_trans _ (Finset.le_sup (f:=fun F : Finset Nat =>
    p+1-(neighbours t p Q F).card+(k-2)*F.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,independent⟩))
  exact Nat.add_le_add_right (by omega) _

#print axioms paid
end Erdos556External.C13ShortReturnAnchorBudget
