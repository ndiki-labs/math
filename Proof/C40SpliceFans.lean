module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import all EvenSeparatorDeficit
import all Erdos556External.CutEdgeBudget
import Mathlib.Tactic.FinCases

namespace Erdos556External.C40SpliceFans
open RamseyC9 Finset
open scoped BigOperators Classical
set_option autoImplicit false

def allowance (k r b : Nat) : Nat := if k=1 then b else max (3*b) (b+r-1)

structure Fans {n : Nat} (G : Graph n) (S B : Finset (Fin n)) (k : Nat) where
  contacts : List (Fin n)
  centres : List (Fin n)
  distinctContacts : contacts.Nodup
  distinctCentres : centres.Nodup
  contactCount : contacts.length=2*k
  centreCount : centres.length=k
  onS : ∀ x∈contacts,x∈S
  onB : ∀ x∈centres,x∈B
  paired : ∀ i : Fin centres.length,
    G.Adj centres[i.val] (contacts[2*i.val]'(by have h:=i.isLt;omega)) ∧
    G.Adj centres[i.val] (contacts[2*i.val+1]'(by have h:=i.isLt;omega))

private theorem pair {α : Type*} (X : Finset α) (many : 1<X.card) :
    ∃ x∈X,∃ y∈X,x≠y := by
  by_contra! no
  exact (Nat.not_le_of_lt many) (Finset.card_le_one.mpr no)

theorem recruit {n k : Nat} (G : Graph n) (S B : Finset (Fin n))
    (count : k=1 ∨ k=2)
    (many : allowance k S.card B.card < ∑ x∈B,(S.filter (G.Adj x)).card) : Nonempty (Fans G S B k) := by
  classical
  let hit (x : Fin n) := S.filter (G.Adj x)
  rcases count with rfl|rfl
  · have find : ∃ x∈B,1<(hit x).card := by
      by_contra! sparse
      have pay := Finset.sum_le_sum (s:=B) sparse
      simp only [allowance,if_true] at many
      change B.card<∑ x∈B,(hit x).card at many
      simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at pay
      omega
    obtain ⟨x,xB,heavy⟩ := find
    obtain ⟨a,ha,b,hb,ab⟩ := pair _ heavy
    obtain ⟨aS,xa⟩ := mem_filter.mp ha
    obtain ⟨bS,xb⟩ := mem_filter.mp hb
    refine ⟨⟨[a,b],[x],by simp [ab],by simp,rfl,rfl,?_ ,?_,?_⟩⟩
    · intro v membership
      simp only [List.mem_cons,List.not_mem_nil,or_false] at membership
      rcases membership with rfl|rfl
      · exact aS
      exact bS
    · intro v membership
      have eq : v=x := by simpa using membership
      exact eq.symm ▸ xB
    intro i
    fin_cases i
    exact ⟨xa,xb⟩
  · have pay3 : 3*B.card<∑ x∈B,(hit x).card := by
      exact (Nat.le_max_left _ _).trans_lt (by simpa only [allowance,ite_eq_right (by decide : (2:Nat)≠1)] using many)
    have pay1 : B.card+S.card-1<∑ x∈B,(hit x).card := by
      exact (Nat.le_max_right _ _).trans_lt (by simpa only [allowance,ite_eq_right (by decide : (2:Nat)≠1)] using many)
    have high : ∃ x∈B,3<(hit x).card := by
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
      have xCap := Finset.card_le_card (Finset.filter_subset (G.Adj x) S)
      change (hit x).card≤S.card at xCap
      have positive := Finset.card_pos.mpr ⟨x,xB⟩
      omega
    obtain ⟨y,yB,yHigh⟩ := another
    obtain ⟨a,ha,b,hb,ab⟩ := pair _ yHigh
    let left := ((hit x).erase a).erase b
    have room : 1<left.card := by
      have first := Finset.pred_card_le_card_erase (s:=hit x) (a:=a)
      have second := Finset.pred_card_le_card_erase (s:=(hit x).erase a) (a:=b)
      change 1<(((hit x).erase a).erase b).card
      omega
    obtain ⟨c,hc,e,he,ce⟩ := pair left room
    have cb := (mem_erase.mp hc).1
    have ca := (mem_erase.mp (mem_erase.mp hc).2).1
    have hc' := (mem_erase.mp (mem_erase.mp hc).2).2
    have eb := (mem_erase.mp he).1
    have ea := (mem_erase.mp (mem_erase.mp he).2).1
    have he' := (mem_erase.mp (mem_erase.mp he).2).2
    obtain ⟨aS,ya⟩ := mem_filter.mp ha
    obtain ⟨bS,yb⟩ := mem_filter.mp hb
    obtain ⟨cS,xc⟩ := mem_filter.mp hc'
    obtain ⟨eS,xe⟩ := mem_filter.mp he'
    have yx := (mem_erase.mp yB).1
    refine ⟨⟨[a,b,c,e],[y,x],by simp [ab,ca.symm,ea.symm,cb.symm,eb.symm,ce],by simp [yx],
      rfl,rfl,?_,?_,?_⟩⟩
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

#print axioms recruit
end Erdos556External.C40SpliceFans
