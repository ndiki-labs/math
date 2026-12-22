module
public meta import Lean.PrivateName
import all C13HeavyPentagonBudget
import all C13PentagonTerminalSupport
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Christian Hissibini, private. Account for the actual remainder and classify the
physical cuts between disjoint pentagons by their size and occupied endpoints. -/
namespace Erdos556External.C13Order47PureLedger

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "pureLedger%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonPartitionBudget name.getId))
macro "cutHalf%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalSupport name.getId))
macro "actualContacts%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

noncomputable local instance {ι : Type} [Fintype ι] : Fintype (Option ι) :=
  C13PentagonPartitionBudget.optionFintype

theorem actual_partition {n m t : Nat} (G : Graph n) (family : Fin t→Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5)
    (apart : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices))
    (terminal : ∀ i,Disjoint (Set.range (family i).vertices) (Set.range label))
    (cover : (Finset.univ : Finset (Option (Fin t))).biUnion (block family label)=Finset.univ) :
    2*G.edgeCount≤2*(G.induced label label.injective).edgeCount+
      10*t+(∑ i : Fin t,∑ j∈Finset.univ.erase i,C13RimCutContacts.count (family i) (family j))+
      2*(∑ i : Fin t,directed G (image (family i).vertices) (image label)) := by
  classical
  have allApart {i j : Option (Fin t)} (different : i≠j) :
      Disjoint (block family label i) (block family label j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    cases i with
    | none =>
      cases j with
      | none => exact different rfl
      | some j =>
        have atLeft : x∈Set.range label := by simpa [block,image] using hx
        have atRight : x∈Set.range (family j).vertices := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (terminal j) atRight atLeft
    | some i =>
      have atLeft : x∈Set.range (family i).vertices := by simpa [block,image] using hx
      cases j with
      | none =>
        have atRight : x∈Set.range label := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (terminal i) atLeft atRight
      | some j =>
        have atRight : x∈Set.range (family j).vertices := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (apart fun eq=>different (congrArg some eq)) atLeft atRight
  have total := C13PartitionEdgeLedger.partition G (block family label) @allApart cover
  rw [(pureLedger% Erdos556External.C13PentagonPartitionBudget.option_sum) (fun i=>∑ j : Option (Fin t),directed G (block family label i) (block family label j))] at total
  have first (i : Fin t) :
      (∑ j : Option (Fin t),directed G (block family label (some i)) (block family label j))=
      (∑ j : Fin t,directed G (image (family i).vertices) (image (family j).vertices))+
        directed G (image (family i).vertices) (image label) := (pureLedger% Erdos556External.C13PentagonPartitionBudget.option_sum) _
  have last :
      (∑ j : Option (Fin t),directed G (block family label none) (block family label j))=
      (∑ j : Fin t,directed G (image label) (image (family j).vertices))+directed G (image label) (image label) :=
    (pureLedger% Erdos556External.C13PentagonPartitionBudget.option_sum) _
  simp_rw [first,last,Finset.sum_add_distrib] at total
  have mirror : (∑ i : Fin t,directed G (image label) (image (family i).vertices))=
      ∑ i : Fin t,directed G (image (family i).vertices) (image label) :=
    Finset.sum_congr rfl (fun i _=>symmetric G _ _)
  rw [mirror,diagonal,(pureLedger% Erdos556External.C13PentagonPartitionBudget.induce_eq)] at total
  let score (i j : Fin t) := directed G (image (family i).vertices) (image (family j).vertices)
  have self (i : Fin t) : score i i≤10 := by
    unfold score
    rw [diagonal,(pureLedger% Erdos556External.C13PentagonPartitionBudget.induce_eq)]
    have bound := C13ShortestOddRim.rim_ceiling G (family i) (by decide) shorter
    omega
  have split (i : Fin t) : (∑ j : Fin t,score i j)=(∑ j∈Finset.univ.erase i,score i j)+score i i :=
    (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ _)).symm
  have crossing (i j : Fin t) : score i j=C13RimCutContacts.count (family i) (family j) :=
    C13RimCutContacts.cut (family i) (family j)
  have internal := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>self i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at internal
  change 2*G.edgeCount=(∑ i : Fin t,∑ j : Fin t,score i j)+_+(_+_) at total
  simp_rw [split,Finset.sum_add_distrib] at total
  simp only [crossing] at total internal
  omega

def off {t : Nat} (A : Finset (Fin t)) : Finset (Fin t × Fin t) :=
  (A ×ˢ A).filter (fun pair => pair.1 ≠ pair.2)

private theorem card_off {t : Nat} (A : Finset (Fin t)) : (off A).card=A.card*(A.card-1) := by
  have h := (cutHalf% Erdos556External.C13PentagonTerminalSupport.count_supported) A A
  change (((A ×ˢ A) ∪ (A ×ˢ A)).filter (fun pair=>pair.1≠pair.2)).card +
    (A∩A).card*(A∩A).card+(A∩A).card=2*(A.card*A.card) at h
  rw [Finset.union_self,Finset.inter_self] at h
  change (off A).card + A.card * A.card + A.card = 2 * (A.card * A.card) at h
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

private theorem sum_off {t : Nat} (f : Fin t → Fin t → Nat) :
    (∑ z ∈ off (Finset.univ : Finset (Fin t)), f z.1 z.2) =
      ∑ i : Fin t,∑ j ∈ Finset.univ.erase i, f i j := by
  classical
  unfold off
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_filter]
  have h : (Finset.univ : Finset (Fin t)).filter (fun j=>i≠j)=Finset.univ.erase i := by
    ext j
    simp [ne_comm]
  rw [h]

def narrowCuts {n t : Nat} {G : Graph n} (P : Fin t→Rim G 5) : Finset (Fin t × Fin t) :=
  (Finset.univ : Finset (Fin t × Fin t)).filter
    (fun z => z.1≠z.2 ∧ C13RimCutContacts.count (P z.1) (P z.2)≤1)

theorem classified {n t : Nat} (G : Graph n) (P : Fin t→Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) :
    ∃ h j : Nat, h≤t ∧
      j≤(t-h)*(t-h-1) ∧ h+j+(narrowCuts P).card≤t*(t-1) ∧
      (∑ i : Fin t,∑ w∈Finset.univ.erase i,C13RimCutContacts.count (P i) (P w))+
        5*(narrowCuts P).card ≤ 6*(t*(t-1))+4*h+j := by
  classical
  let D := off (Finset.univ : Finset (Fin t))
  let cut (i j : Fin t) := C13RimCutContacts.count (P i) (P j)
  let high := D.filter (fun z=>8≤cut z.1 z.2)
  let seven := D.filter (fun z=>cut z.1 z.2=7)
  let small := narrowCuts P
  have different {z : Fin t × Fin t} (inside : z∈D) : z.1≠z.2 := (Finset.mem_filter.mp inside).2
  have allMem {z : Fin t × Fin t} (ne : z.1≠z.2) : z∈D :=
    Finset.mem_filter.mpr ⟨by simp,ne⟩
  have rotation {i j : Fin t} : cut i j=C13PentagonCutMatching.count (P i) (P j) := by
    unfold cut
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
  have strongUnique {i j k : Fin t} (ij : i≠j) (ik : i≠k) (one : 8≤cut i j) (two : 7≤cut i k) : j=k := by
    rw [rotation] at one two
    exact C13SevenEightPentagonCuts.screened G P short avoid apart ij ik one two
  let occupied := high.image Prod.fst
  let fresh : Finset (Fin t) := Finset.univ \ occupied
  have injection : Set.InjOn (fun z : Fin t × Fin t => z.1) (↑high : Set (Fin t × Fin t)) := by
    rintro ⟨i,j⟩ hj ⟨k,l⟩ hl same
    change i=k at same
    subst k
    obtain ⟨inD,heavy⟩ := Finset.mem_filter.mp hj
    obtain ⟨inD',other⟩ := Finset.mem_filter.mp hl
    exact Prod.ext rfl (strongUnique (different inD) (different inD') heavy (Nat.le_of_succ_le other))
  have sameSize : occupied.card=high.card := Finset.card_image_of_injOn injection
  have total : fresh.card+high.card=t := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ occupied)
    simpa only [fresh,sameSize,Finset.card_univ,Fintype.card_fin] using h
  have spare : seven⊆off fresh := by
    rintro ⟨i,j⟩ hz
    obtain ⟨onD,eq⟩ := Finset.mem_filter.mp hz
    have ne := different onD
    change cut i j=7 at eq
    have available {a b : Fin t} (ab : a≠b) (middle : cut a b=7) : a∈fresh := by
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rintro paid
      obtain ⟨⟨x,y⟩,w,hr⟩ := Finset.mem_image.mp paid
      change x=a at hr
      subst x
      obtain ⟨atD,heavy⟩ := Finset.mem_filter.mp w
      change 8≤cut a y at heavy
      have dy : a≠y := different atD
      have sameMate := strongUnique dy ab heavy (by omega)
      rw [sameMate,middle] at heavy
      omega
    have symm : cut j i=7 := (C13RimCutContacts.symmetric _ _).trans eq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨available ne eq,available ne.symm symm⟩,ne⟩
  have spareCap := Finset.card_le_card spare
  rw [card_off,show fresh.card=t-high.card by omega] at spareCap
  have half : high.card≤t := by omega
  have disjointHS : Disjoint high seven := Finset.disjoint_left.mpr (by
    intro z hi mid
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp mid).2
    omega)
  have disjointS : Disjoint (high∪seven) small := Finset.disjoint_left.mpr (by
    intro z h s
    have low := (Finset.mem_filter.mp s).2.2
    change cut z.1 z.2≤1 at low
    rcases Finset.mem_union.mp h with hi|mid
    · have a := (Finset.mem_filter.mp hi).2
      omega
    have a := (Finset.mem_filter.mp mid).2
    omega)
  have smallSub : small⊆D := fun _ hx=>allMem (Finset.mem_filter.mp hx).2.1
  have budget : ((high∪seven)∪small).card≤D.card :=
    Finset.card_le_card (Finset.union_subset (Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)) smallSub)
  rw [Finset.card_union_of_disjoint disjointS,Finset.card_union_of_disjoint disjointHS,
    card_off,Finset.card_univ,Fintype.card_fin] at budget
  refine ⟨high.card,seven.card,half,spareCap,budget,?_⟩
  let addFor (S : Finset (Fin t × Fin t)) (w : Nat) (z : Fin t × Fin t) :=
    if z∈S then w else 0
  have point (z : Fin t × Fin t) (hz : z∈D) :
      cut z.1 z.2 + addFor small 5 z ≤ 6+addFor high 4 z+addFor seven 1 z := by
    by_cases low : z∈small
    · have h := (Finset.mem_filter.mp low).2.2
      change cut z.1 z.2≤1 at h
      simp only [addFor,ite_eq_left low]
      omega
    simp only [addFor,ite_eq_right low,Nat.add_zero]
    by_cases huge : 8≤cut z.1 z.2
    · have ten := C13PentagonCutMatching.count_at_most_ten G (P z.1) (P z.2) short (apart (different hz))
      rw [←rotation] at ten
      have here : z∈high := Finset.mem_filter.mpr ⟨hz,huge⟩
      simp only [ite_eq_left here]
      omega
    by_cases medium : cut z.1 z.2=7
    · have here : z∈seven := Finset.mem_filter.mpr ⟨hz,medium⟩
      simp only [medium,ite_eq_left here]
      omega
    omega
  have main := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib] at main
  have weights (S : Finset (Fin t × Fin t)) (sub : S⊆D) (w : Nat) :
      (∑ z∈D, addFor S w z)=S.card*w := by
    unfold addFor
    rw [←Finset.sum_filter]
    have only : D.filter (fun z=>z∈S)=S := by
      ext z
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨sub h,h⟩⟩
    rw [only,Finset.sum_const,Nat.nsmul_eq_mul]
  rw [weights small smallSub,weights high (Finset.filter_subset _ _),
    weights seven (Finset.filter_subset _ _), Finset.sum_const,Nat.nsmul_eq_mul,
    card_off,Finset.card_univ,Fintype.card_fin] at main
  rw [←sum_off]
  change (∑ x∈D,cut x.1 x.2)+5*small.card≤6*(t*(t-1))+4*high.card+seven.card
  omega

#print axioms actual_partition
#print axioms classified
end Erdos556External.C13Order47PureLedger
