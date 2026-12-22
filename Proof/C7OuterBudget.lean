module
import all C7OuterLedger
import all C7OuterStructure
namespace Erdos556External.C7OuterBudget
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
open C7OuterLedger C7OuterStructure
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
open scoped Classical BigOperators
variable {G : Graph 25} {A B U V : Finset (Fin 25)} {z : Fin 25}

def loss (a b : Nat) := min (a-5) (a+b-12)

theorem limit (s : Stage G A B) (oz : Away (plus G A B) (plus G B A) z) :
    (contacts G (plus G A B) z).card≤loss (plus G A B).card (plus G B A).card+1 := by
  let P := plus G A B
  let Q := plus G B A
  have sub : contacts G P z ⊆ contacts G A z ∪ (P \ A) := by
    intro a h
    obtain ⟨p,e⟩ := member.mp h
    by_cases old : a∈A
    · exact Finset.mem_union_left _ (member.mpr ⟨old,e⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨p,old⟩)
  have cut := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have left : A ⊆ P := base
  have right : B ⊆ Q := base
  rw [Finset.card_sdiff_of_subset left] at cut
  have weakA := weak (mirror oz)
  have total := s.over
  have lower := s.minA
  have p := Finset.card_le_card left
  have q := Finset.card_le_card right
  change (contacts G P z).card≤loss P.card Q.card+1
  unfold loss
  omega

theorem row (s : Stage G A B) (absent : ¬ContainsExact G 7)
    (oz : Away (plus G A B) (plus G B A) z) :
    (contacts G (plus G A B ∪ plus G B A) z).card≤
      1+(if z∈grow G B A then loss (plus G A B).card (plus G B A).card else 0)+
        (if z∈grow G A B then loss (plus G B A).card (plus G A B).card else 0) := by
  have alt : (contacts G (plus G A B ∪ plus G B A) z)⊆contacts G (plus G A B) z ∨
      (contacts G (plus G A B ∪ plus G B A) z)⊆contacts G (plus G B A) z := by
    by_cases h : ∃ x,x∈plus G A B ∧ G.Adj x z
    · obtain ⟨x,hx,xz⟩ := h
      left
      intro y hy
      obtain ⟨mem,e⟩ := member.mp hy
      exact member.mpr ⟨(Finset.mem_union.mp mem).resolve_right
        (fun p=>uniqueSide absent s.core s.other s.size oz hx p xz (G.symmetric e)),e⟩
    right
    intro y hy
    obtain ⟨mem,e⟩ := member.mp hy
    exact member.mpr ⟨(Finset.mem_union.mp mem).resolve_left (fun p=>h ⟨_,p,G.symmetric e⟩),e⟩
  rcases alt with sub|sub
  · have price := Finset.card_le_card sub
    by_cases high : z∈grow G B A
    · rw [ite_eq_left high]
      have := limit s oz
      omega
    have low : (contacts G (plus G A B) z).card≤1 := by
      by_contra! bad
      exact high (plus_mem.mpr (Or.inr ⟨mirror oz,bad⟩))
    omega
  have price := Finset.card_le_card sub
  by_cases high : z∈grow G A B
  · rw [ite_eq_left high]
    have := limit (swapped s) (mirror oz)
    omega
  have low : (contacts G (plus G B A) z).card≤1 := by
    by_contra! bad
    exact high (plus_mem.mpr (Or.inr ⟨oz,bad⟩))
  omega

theorem charge (G : Graph 25) (A B : Finset (Fin 25)) (k : Nat) :
    (∑ x∈(plus G A B ∪ plus G B A)ᶜ,if x∈grow G A B then k else 0)=
      ((grow G A B).card-(plus G A B).card)*k := by
  have p : ((plus G A B ∪ plus G B A)ᶜ.filter (fun x=>x∈grow G A B)) =
      grow G A B \ plus G A B := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff,not_or]
    constructor
    · exact fun h=>⟨h.2,h.1.1⟩
    rintro ⟨h,n⟩
    obtain ⟨out,_⟩ := (plus_mem.mp h).resolve_left n
    exact ⟨out,h⟩
  rw [←Finset.sum_filter,p,Finset.sum_const,Nat.nsmul_eq_mul,
    Finset.card_sdiff_of_subset (show plus G A B⊆grow G A B from base)]

theorem strengthened (s : Stage G A B) (absent : ¬ContainsExact G 7) (d : Nat)
    (front : d+edges G (plus G A B ∪ plus G B A)≤(plus G A B).card*(plus G B A).card)
    (cap : (plus G A B ∪ plus G B A)ᶜ.card≤13) :
    d+G.edgeCount≤(plus G A B).card*(plus G B A).card+
      price (plus G A B ∪ plus G B A)ᶜ.card+(plus G A B ∪ plus G B A)ᶜ.card+
      ((grow G B A).card-(plus G B A).card)*loss (plus G A B).card (plus G B A).card+
      ((grow G A B).card-(plus G A B).card)*loss (plus G B A).card (plus G A B).card := by
  let P := plus G A B
  let Q := plus G B A
  have dis : Disjoint (P ∪ Q)ᶜ (P ∪ Q) := Finset.disjoint_left.mpr (fun {_} hc h=>Finset.mem_compl.mp hc h)
  have tally := join G dis
  rw [show (P ∪ Q)ᶜ ∪ (P ∪ Q)=Finset.univ from (Finset.union_comm _ _).trans (Finset.union_compl _),all_edges] at tally
  have back := C7OuterLedger.cap absent cap
  have rows := Finset.sum_le_sum (s:=(P ∪ Q)ᶜ) (fun x hx=>row s absent
    (show Away P Q x from not_or.mp (fun u=>Finset.mem_compl.mp hx (Finset.mem_union.mpr u))))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at rows
  have first := charge G A B (loss Q.card P.card)
  have second := charge G B A (loss P.card Q.card)
  rw [Finset.union_comm] at second
  unfold P Q at *
  omega

theorem budget (s : Stage G A B) (absent : ¬ContainsExact G 7)
    (cap : (plus G A B ∪ plus G B A)ᶜ.card≤13) :
    G.edgeCount≤(plus G A B).card*(plus G B A).card+
      price (plus G A B ∪ plus G B A)ᶜ.card+(plus G A B ∪ plus G B A)ᶜ.card+
      ((grow G B A).card-(plus G B A).card)*loss (plus G A B).card (plus G B A).card+
      ((grow G A B).card-(plus G A B).card)*loss (plus G B A).card (plus G A B).card := by
  have front := biBound (independent absent s.core s.other) (independent absent s.other s.core)
    (separate absent s.core)
  simpa only [Nat.zero_add] using strengthened s absent 0 (by rw [Nat.zero_add];exact front) cap

#print axioms strengthened
#print axioms budget
end Erdos556External.C7OuterBudget
