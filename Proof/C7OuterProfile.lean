module
import all C7OuterNumeric
namespace Erdos556External.C7OuterProfile
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
open C7OuterLedger C7OuterStructure C7OuterBudget C7OuterNumeric
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 31000
set_option synthInstance.maxSize 2048
variable {G : Graph 25} {A B : Finset (Fin 25)}

theorem numeric :
    ∀ l : Fin 10,5≤l.val→∀ r : Fin 13,l.val≤r.val→min (l.val+11) (l.val+r.val)<18→
    ∀ p : Fin 10,5≤p.val→p.val≤l.val→∀ q : Fin 13,5≤q.val→q.val≤r.val→12≤p.val+q.val→
    score l.val r.val p.val q.val<100 := by
  intro l
  fin_cases l <;> decide +kernel

theorem large (s : Stage G A B) (absent : ¬ContainsExact G 7)
    (ng : NoGift G) (dense : 100≤G.edgeCount)
    (low : (grow G A B).card≤9) (order : (grow G A B).card≤(grow G B A).card) :
    7≤(grow G A B).card ∧ 18≤(grow G A B).card+(grow G B A).card := by
  have maxr := limited ng (clean absent s.other s.core (by have:=s.size;omega))
  have p := Finset.card_le_card (show A ⊆ plus G A B from base)
  have q := Finset.card_le_card (show B ⊆ plus G B A from base)
  have pl := Finset.card_le_card (show plus G A B ⊆ grow G A B from base)
  have qr := Finset.card_le_card (show plus G B A ⊆ grow G B A from base)
  have tot := s.over
  have minP := s.minA
  have minQ := s.minB
  by_contra fail
  have bad : (grow G A B).card<7 ∨ (grow G A B).card+(grow G B A).card<18 := by omega
  have formula : (plus G A B ∪ plus G B A)ᶜ.card=25-((plus G A B).card+(plus G B A).card) := by
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint (separate absent s.core)]
  have bill := budget s absent (by omega)
  rw [formula] at bill
  have check := numeric ⟨(grow G A B).card,by omega⟩ (by simp;omega)
    ⟨(grow G B A).card,by omega⟩ order (by simp;omega)
    ⟨(plus G A B).card,by omega⟩ (by simp;omega) pl
    ⟨(plus G B A).card,by omega⟩ (by simp;omega) qr (by simp;omega)
  exact Nat.not_le.mpr check (dense.trans bill)

structure Reserves (G : Graph 25) (A B : Finset (Fin 25)) : Prop where
  base : Stage G A B
  small : (grow G A B).card≤9
  ordered : (grow G A B).card≤(grow G B A).card
  lower : 7≤(grow G A B).card
  upper : (grow G B A).card≤12
  reserve : 4≤(grow G A B ∪ grow G B A)ᶜ.card ∧ (grow G A B ∪ grow G B A)ᶜ.card≤7
  independent : Stable G (grow G A B)
  independent' : Stable G (grow G B A)
  disjoint : Disjoint (grow G A B) (grow G B A)
  exclusive : ∀ z,Away (grow G A B) (grow G B A) z→
    ∀ x∈grow G A B,∀ y∈grow G B A,G.Adj x z→G.Adj y z→False

theorem assembled (absent : ¬ContainsExact G 7) (ng : NoGift G) (dense : 100≤G.edgeCount) :
    ∃ A B,Reserves G A B := by
  obtain ⟨A,B,s,low,order⟩ := single absent ng dense
  obtain ⟨l,m⟩ := large s absent ng dense low order
  have maxr := limited ng (clean absent s.other s.core (by have:=s.size;omega))
  have sep := apart absent s.core s.other s.size
  refine ⟨A,B,s,low,order,l,maxr,?_,clean absent s.core s.other s.size,
    clean absent s.other s.core (by have:=s.size;omega),sep,?_⟩
  · rw [Finset.card_compl,Fintype.card_fin,Finset.card_union_of_disjoint sep]
    omega
  intro z oz x hx y hy e f
  exact avoid absent s.core s.other s.size s.straight s.small oz hx hy e f

#print axioms assembled
end Erdos556External.C7OuterProfile
