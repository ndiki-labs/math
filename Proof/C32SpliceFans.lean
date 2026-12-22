module
import all C40SpliceFans

/-! Two inserted centres can use disjoint pairs or a shared middle contact. -/
namespace Erdos556External.C32SpliceFans

open RamseyC9 Finset
open scoped BigOperators Classical
set_option autoImplicit false

def allowance (k r b : Nat) : Nat := if k=1 then b else max (2*b) (b+r-1)

def slot (shared : Bool) (i : Nat) : Nat := if shared then i else 2*i

theorem slot_lt {shared : Bool} {l k i : Nat}
    (count : l=2*k-(if shared then 1 else 0)) (two : shared=true → k=2) (hi : i<k) :
    slot shared i+1<l := by
  cases shared <;> simp_all [slot] <;> omega

structure Fans {n : Nat} (G : Graph n) (S B : Finset (Fin n)) (k : Nat) where
  shared : Bool
  contacts : List (Fin n)
  centres : List (Fin n)
  distinctContacts : contacts.Nodup
  distinctCentres : centres.Nodup
  contactCount : contacts.length=2*k-(if shared then 1 else 0)
  centreCount : centres.length=k
  sharedOnly : shared=true → k=2
  onS : ∀ x∈contacts,x∈S
  onB : ∀ x∈centres,x∈B
  paired : ∀ i : Fin centres.length,
    G.Adj centres[i.val] (contacts[slot shared i.val]'(by
      have h := slot_lt contactCount sharedOnly (i.isLt.trans_eq centreCount)
      omega)) ∧
    G.Adj centres[i.val] (contacts[slot shared i.val+1]'(
      slot_lt contactCount sharedOnly (i.isLt.trans_eq centreCount)))

def ofSeparate {n k : Nat} {G : Graph n} {S B : Finset (Fin n)}
    (F : C40SpliceFans.Fans G S B k) : Fans G S B k :=
  ⟨false,F.contacts,F.centres,F.distinctContacts,F.distinctCentres,F.contactCount,F.centreCount,
    (by intro impossible;cases impossible),F.onS,F.onB,by
      intro i
      simpa only [slot, Bool.false_eq_true, ite_false] using F.paired i⟩

private theorem pair {α : Type*} (X : Finset α) (many : 1<X.card) :
    ∃ x∈X,∃ y∈X,x≠y := by
  by_contra! no
  exact (Nat.not_le_of_lt many) (Finset.card_le_one.mpr no)

theorem recruit {n k : Nat} (G : Graph n) (S B : Finset (Fin n))
    (count : k=1 ∨ k=2)
    (many : allowance k S.card B.card < ∑ x∈B,(S.filter (G.Adj x)).card) :
    Nonempty (Fans G S B k) := by
  classical
  let hit (x : Fin n) := S.filter (G.Adj x)
  rcases count with rfl|rfl
  · have older : C40SpliceFans.allowance 1 S.card B.card < ∑ x∈B,(hit x).card := by
      simpa only [C40SpliceFans.allowance,allowance,ite_true] using many
    obtain ⟨F⟩ := C40SpliceFans.recruit G S B (Or.inl rfl) older
    exact ⟨ofSeparate F⟩
  have pay2 : 2*B.card<∑ x∈B,(hit x).card :=
    (Nat.le_max_left _ _).trans_lt
      (by simpa only [allowance,ite_eq_right (by decide : (2:Nat)≠1)] using many)
  have pay1 : B.card+S.card-1<∑ x∈B,(hit x).card :=
    (Nat.le_max_right _ _).trans_lt
      (by simpa only [allowance,ite_eq_right (by decide : (2:Nat)≠1)] using many)
  have high : ∃ x∈B,2<(hit x).card := by
    by_contra! sparse
    have pay := Finset.sum_le_sum (s:=B) sparse
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at pay
    omega
  obtain ⟨x,xB,xHigh⟩ := high
  have another : ∃ y∈B.erase x,1<(hit y).card := by
    by_contra! sparse
    have rest := Finset.sum_le_sum (s:=B.erase x) sparse
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem xB] at rest
    have exactSum := Finset.sum_erase_add B (fun z=>(hit z).card) xB
    have xCap : (hit x).card≤S.card := card_le_card (filter_subset (G.Adj x) S)
    have positive := Finset.card_pos.mpr ⟨x,xB⟩
    omega
  obtain ⟨y,yB,yHigh⟩ := another
  obtain ⟨a,ha,b,hb,ab⟩ := pair _ yHigh
  obtain ⟨aS,ya⟩ := mem_filter.mp ha
  obtain ⟨bS,yb⟩ := mem_filter.mp hb
  have yx := (mem_erase.mp yB).1
  let left := ((hit x).erase a).erase b
  have first := Finset.pred_card_le_card_erase (s:=hit x) (a:=a)
  have second := Finset.pred_card_le_card_erase (s:=(hit x).erase a) (a:=b)
  change (hit x).card-1≤((hit x).erase a).card at first
  change ((hit x).erase a).card-1≤left.card at second
  have inHit {v : Fin n} (mem : v∈left) : v∈hit x := mem_of_mem_erase (mem_of_mem_erase mem)
  have notA {v : Fin n} (mem : v∈left) : v≠a := (mem_erase.mp (mem_of_mem_erase mem)).1
  have notB {v : Fin n} (mem : v∈left) : v≠b := (mem_erase.mp mem).1
  by_cases roomy : 1<left.card
  · obtain ⟨c,hc,e,he,ce⟩ := pair left roomy
    obtain ⟨cS,xc⟩ := mem_filter.mp (inHit hc)
    obtain ⟨eS,xe⟩ := mem_filter.mp (inHit he)
    refine ⟨⟨false,[a,b,c,e],[y,x],
      by simp [ab,(notA hc).symm,(notB hc).symm,(notA he).symm,(notB he).symm,ce],
      by simp [yx],rfl,rfl,by decide,?_,?_,?_⟩⟩
    · intro v membership
      simp only [List.mem_cons,List.not_mem_nil,or_false] at membership
      rcases membership with rfl|rfl|rfl|rfl
      · exact aS
      · exact bS
      · exact cS
      exact eS
    · intro v membership
      simp only [List.mem_cons,List.not_mem_nil,or_false] at membership
      rcases membership with rfl|rfl
      · exact mem_of_mem_erase yB
      exact xB
    intro i
    fin_cases i
    · exact ⟨ya,yb⟩
    exact ⟨xc,xe⟩
  have bx : b∈hit x := by
    by_contra missing
    have missing' : b∉(hit x).erase a := fun hb=>missing (mem_of_mem_erase hb)
    have same : left=(hit x).erase a := erase_eq_of_notMem missing'
    have sameCount : left.card=((hit x).erase a).card := congrArg Finset.card same
    omega
  have xb := (mem_filter.mp bx).2
  obtain ⟨c,hc⟩ := card_pos.mp (show 0<left.card by omega)
  obtain ⟨cS,xc⟩ := mem_filter.mp (inHit hc)
  refine ⟨⟨true,[a,b,c],[y,x],by simp [ab,(notA hc).symm,(notB hc).symm],by simp [yx],
    rfl,rfl,fun _=>rfl,?_,?_,?_⟩⟩
  · intro v membership
    simp only [List.mem_cons,List.not_mem_nil,or_false] at membership
    rcases membership with rfl|rfl|rfl
    · exact aS
    · exact bS
    exact cS
  · intro v membership
    simp only [List.mem_cons,List.not_mem_nil,or_false] at membership
    rcases membership with rfl|rfl
    · exact mem_of_mem_erase yB
    exact xB
  intro i
  fin_cases i
  · exact ⟨ya,yb⟩
  exact ⟨xb,xc⟩

#print axioms recruit
end Erdos556External.C32SpliceFans
