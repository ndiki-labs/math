module
import all C7OuterLedger
import all C7OuterPair
namespace Erdos556External.C7OuterCharge
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
open C7OuterStructure C7OuterPair C7OuterLedger
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
open scoped Classical BigOperators
variable {G : Graph 25} {P Q : Finset (Fin 25)} {x y b c : Fin 25}
noncomputable def weight (G : Graph 25) (P Q : Finset (Fin 25)) :=
  ∑ p∈P,(contacts G Q p).card

theorem full (G : Graph 25) (P Q : Finset (Fin 25)) : weight G P Q≤P.card*Q.card := by
  have cap (p : Fin 25) (_ : p∈P) : (contacts G Q p).card≤Q.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [weight] using Finset.sum_le_sum (s:=P) cap

theorem erase (hb : b∈P) (hc : c∈P) (bc : b≠c)
    (sep : Disjoint (contacts G Q b) (contacts G Q c)) {d : Nat}
    (cap : d+weight G ((P.erase b).erase c) Q≤((P.erase b).erase c).card*Q.card) :
    d+Q.card+weight G P Q≤P.card*Q.card := by
  have keep : c∈P.erase b := Finset.mem_erase.mpr ⟨bc.symm,hc⟩
  have bill : (contacts G Q b).card+(contacts G Q c).card≤Q.card := by
    rw [←Finset.card_union_of_disjoint sep]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have left := Finset.add_sum_erase P (fun u=>(contacts G Q u).card) hb
  have next := Finset.add_sum_erase (P.erase b) (fun u=>(contacts G Q u).card) keep
  have size1 := congrArg (fun t=>t*Q.card) (Finset.card_erase_add_one hb)
  have size2 := congrArg (fun t=>t*Q.card) (Finset.card_erase_add_one keep)
  simp only [Nat.add_mul,Nat.one_mul] at size1 size2
  unfold weight at cap ⊢
  omega

theorem first (h : Missing G P Q x y) : Q.card+weight G P Q≤P.card*Q.card := by
  obtain ⟨u,hu,ux,_⟩ := contact h.many x
  obtain ⟨v,hv,vy,vu⟩ := contact h.many' u
  have sep := h.exclusion u (member.mpr ⟨hu,G.symmetric ux⟩) v
    (member.mpr ⟨hv,G.symmetric vy⟩) vu.symm
  simpa only [Nat.zero_add] using erase hu hv vu.symm sep (d:=0)
    (by rw [Nat.zero_add];exact full G _ _)

theorem second (h : Missing G P Q x y)
    (dis : Disjoint (contacts G P x) (contacts G P y)) : 2*Q.card+weight G P Q≤P.card*Q.card := by
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<(contacts G P x).card from h.many)
  obtain ⟨c,hc,d,hd,cd⟩ := Finset.one_lt_card.mp (show 1<(contacts G P y).card from h.many')
  have ne {i j} (hi : i∈contacts G P x) (hj : j∈contacts G P y) : i≠j :=
    fun e=>Finset.disjoint_left.mp dis hi (e.symm ▸ hj)
  have left := h.exclusion _ ha _ hc (ne ha hc)
  have right := h.exclusion _ hb _ hd (ne hb hd)
  have bp : b∈(P.erase a).erase c := Finset.mem_erase.mpr
    ⟨ne hb hc,Finset.mem_erase.mpr ⟨ab.symm,(member.mp hb).1⟩⟩
  have dp : d∈(P.erase a).erase c := Finset.mem_erase.mpr
    ⟨cd.symm,Finset.mem_erase.mpr ⟨(ne ha hd).symm,(member.mp hd).1⟩⟩
  have paid := erase bp dp (ne hb hd) right (d:=0) (by rw [Nat.zero_add];exact full G _ _)
  rw [Nat.zero_add] at paid
  rw [two_mul]
  exact erase (member.mp ha).1 (member.mp hc).1 (ne ha hc) left paid

theorem incidence (sa : Stable G P) (sb : Stable G Q) (dis : Disjoint P Q) :
    edges G (P∪Q)=weight G P Q := by
  rw [join G dis,stable_zero sa,stable_zero sb]
  exact Nat.zero_add _

#print axioms second
end Erdos556External.C7OuterCharge
