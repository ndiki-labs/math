module
import all C12SpokeNormalization
import all C12ShortestRimBudget

/-! Christian Hissibini, private. The chord and attachment bounds of
a shortest odd rim, as used by the non-bipartite C13 block reduction. -/
namespace Erdos556External.C13ShortestOddRim

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C12SpokeNormalization
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

def MissingShorterOdd {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∀ j,j%2=1 → j<k → ¬G.ContainsCycle j

private theorem zero_step {k : Nat} (a : Fin k) : cycleStep a 0=a := by
  apply Fin.ext
  change (a.val+0)%k=a.val
  simp [Nat.mod_eq_of_lt a.isLt]

theorem chord_absent {n k : Nat} (G : Graph n) (r : Rim G k) (odd : k%2=1)
    (shorter : MissingShorterOdd G k) (a b : Fin k)
    (noNext : Erdos556.next a≠b) (noPrev : Erdos556.next b≠a) :
    G.adj (r.vertices a) (r.vertices b)=false := by
  cases actual : G.adj (r.vertices a) (r.vertices b)
  · rfl
  exfalso
  obtain ⟨d,atB⟩ := (idx_bijection a).2 b
  change cycleStep a d.val=b at atB
  have reverse := shift_reverse a b d.isLt.le atB.symm
  have positive : 0<d.val := by
    by_contra! absent
    have zero : d.val=0 := by omega
    rw [zero,zero_step] at atB
    have loop : G.adj (r.vertices a) (r.vertices a)=true  := by rwa [←atB] at actual
    exact Bool.false_ne_true ((G.loopless _).symm.trans loop)
  have notOne : d.val≠1 := by
    intro one
    rw [one] at atB
    exact noNext atB
  have notLast : d.val≠k-1 := by
    intro last
    rw [show k-d.val=1 by omega] at reverse
    exact noPrev reverse.symm
  by_cases par : d.val%2=0
  · apply shorter (d.val+1) (by omega) (by omega)
    apply C12ShortestRimContacts.closed_by_chord G r d.isLt a
    rw [atB]
    exact (G.symm _ _).trans actual
  apply shorter (k-d.val+1) (by omega) (by omega)
  apply C12ShortestRimContacts.closed_by_chord G r (show k-d.val<k by omega) b
  rwa [←reverse]

theorem spoke_gap {n k : Nat} (G : Graph n) (r : Rim G k) (odd : k%2=1)
    (large : 5≤k) (shorter : MissingShorterOdd G k)
    (x : Fin n) (fresh : outside r x) (i : Fin k) {d : Nat} (hd : d<k)
    (first : i∈touches r x) (last : cycleStep i d∈touches r x) :
    d=0 ∨ d=2 ∨ d=k-2 := by
  by_cases zero : d=0
  · exact Or.inl zero
  have back := shift_reverse i (cycleStep i d) hd.le rfl
  by_cases od : d%2=1
  · apply Or.inr
    apply Or.inr
    by_contra! beyond
    exact shorter (d+2) (by omega) (by omega) (addOne G r hd x fresh i first last)
  apply Or.inr
  apply Or.inl
  by_contra! beyond
  exact shorter (k-d+2) (by omega) (by omega)
    (addOne G r (show k-d<k by omega) x fresh (cycleStep i d) last (back ▸ first))

theorem at_most_two_contacts {n k : Nat} (G : Graph n) (r : Rim G k) (odd : k%2=1)
    (large : 5≤k) (shorter : MissingShorterOdd G k)
    (x : Fin n) (fresh : outside r x) : (touches r x).card≤2 := by
  let A := touches r x
  by_cases empty : A=∅
  · change A.card≤2
    simp [empty]
  obtain ⟨anchor,known⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let left := cycleStep anchor 2
  let right := cycleStep anchor (k-2)
  have apart : left∈A → right∉A := by
    intro leftMem rightMem
    have exactRight : cycleStep left (k-4)=right := by
      unfold left right
      rw [cycleStep_add,show 2+(k-4)=k-2 by omega]
    exact shorter (k-4+2) (by omega) (by omega) (addOne G r
      (show k-4<k by omega) x fresh left leftMem (exactRight.symm ▸ rightMem))
  have cover (b : Fin k) (hb : b∈A) : b=anchor ∨ b=left ∨ b=right := by
    obtain ⟨d,atB⟩ := (idx_bijection anchor).2 b
    change cycleStep anchor d.val=b at atB
    rcases spoke_gap G r odd large shorter x fresh anchor d.isLt known (atB.symm ▸ hb) with h | h | h
    · rw [h,zero_step] at atB
      exact Or.inl atB.symm
    · rw [h] at atB
      exact Or.inr (Or.inl atB.symm)
    rw [h] at atB
    exact Or.inr (Or.inr atB.symm)
  by_cases plus : left∈A
  · have contained : A⊆({anchor,left}:Finset (Fin k)) := by
      intro b hb
      rcases cover b hb with equal | equal | equal
      · exact Finset.mem_insert.mpr (Or.inl equal)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr equal))
      exact (apart plus (equal ▸ hb)).elim
    exact (Finset.card_le_card contained).trans ((Finset.card_insert_le _ _).trans_eq (by simp))
  have contained : A⊆({anchor,right}:Finset (Fin k)) := by
    intro b hb
    rcases cover b hb with equal | equal | equal
    · exact Finset.mem_insert.mpr (Or.inl equal)
    · exact (plus (equal ▸ hb)).elim
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr equal))
  exact (Finset.card_le_card contained).trans ((Finset.card_insert_le _ _).trans_eq (by simp))

theorem rim_ceiling {n k : Nat} (G : Graph n) (r : Rim G k) (odd : k%2=1)
    (shorter : MissingShorterOdd G k) : (G.induced r.vertices r.vertices.injective).edgeCount≤k := by
  have row (a : Fin k) : (touches r (r.vertices a)).card≤2 := by
    let front := Erdos556.next a
    let back := ((Equiv.ofBijective (idx a) (idx_bijection a)) ⟨k-1,by have h:=a.isLt;omega⟩)
    let band : Finset (Fin k) := {front,back}
    have previous (b : Fin k) (h : Erdos556.next b=a) : b=back := by
      have rev := shift_reverse b a (by have h:=a.isLt;omega : 1≤k) h.symm
      exact rev
    have looks : touches r (r.vertices a)⊆band := by
      intro b hb
      by_cases h : Erdos556.next a=b
      · exact Finset.mem_insert.mpr (Or.inl h.symm)
      by_cases old : Erdos556.next b=a
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (previous b old)))
      have ban := chord_absent G r odd shorter a b h old
      have valid := (touches_iff r _ _).mp hb
      exact (Bool.false_ne_true (ban.symm.trans ((G.symm _ _).trans valid))).elim
    exact (Finset.card_le_card looks).trans ((Finset.card_insert_le _ _).trans_eq (by simp))
  have sum := C12ShortestRimBudget.cap_of_rows G r 2 row
  omega

#print axioms at_most_two_contacts
#print axioms rim_ceiling

end Erdos556External.C13ShortestOddRim
