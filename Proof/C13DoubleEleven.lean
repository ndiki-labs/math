module
import all C13ShortestOddRim

/-! Christian Hissibini, private. At odd girth eleven the exterior
vertices with two attachments cannot be adjacent to any attached
exterior vertex in a C13-free graph. -/
namespace Erdos556External.C13DoubleEleven

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C12SpokeNormalization C13ShortestOddRim
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

private theorem directed_contacts {n : Nat} (G : Graph n) (r : Rim G 11)
    (shorter : MissingShorterOdd G 11) (x : Fin n) (fresh : outside r x)
    (two : 2≤(touches r x).card) :
    ∃ a : Fin 11,a∈touches r x ∧ cycleStep a 2∈touches r x := by
  classical
  let A := touches r x
  change 2≤A.card at two
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<A.card by omega)
  have another : 0<(A.erase a).card := by rw [Finset.card_erase_of_mem ha];omega
  obtain ⟨b,inErase⟩ := Finset.card_pos.mp another
  obtain ⟨notA,hb⟩ := Finset.mem_erase.mp inErase
  obtain ⟨d,shifted⟩ := (idx_bijection a).2 b
  change cycleStep a d.val=b at shifted
  have gap := spoke_gap G r (by decide) (by decide) shorter x fresh a d.isLt ha (shifted.symm ▸ hb)
  rcases gap with zero | two | nine
  · rw [zero] at shifted
    have stationary : cycleStep a 0=a := by
      apply Fin.ext
      change (a.val+0)%11=a.val
      simpa only [Nat.add_zero] using Nat.mod_eq_of_lt a.isLt
    exact (notA (shifted.symm.trans stationary)).elim
  · rw [two] at shifted
    exact ⟨a,ha,shifted.symm ▸ hb⟩
  have back := shift_reverse a b d.isLt.le shifted.symm
  rw [nine] at back
  exact ⟨b,hb,back ▸ ha⟩

private theorem gap_of_adjacent {n : Nat} (G : Graph n) (r : Rim G 11)
    (shorter : MissingShorterOdd G 11) (avoid : ¬G.ContainsCycle 13)
    (x y : Fin n) (freshX : outside r x) (freshY : outside r y)
    (xy : x≠y) (edge : G.adj x y=true)
    (a : Fin 11) (first : a∈touches r x) {d : Nat} (room : d<11)
    (last : cycleStep a d∈touches r y) : d=3 ∨ d=8 := by
  by_cases parity : d%2=0
  · have oddCycle := addTwo G r room y x freshY freshX xy.symm
      ((G.symm _ _).trans edge) a first last
    have enough : 11≤d+3 := by
      by_contra! falls
      exact shorter (d+3) (by omega) falls oddCycle
    have notTen : d≠10 := by
      intro eq
      rw [eq] at oddCycle
      exact avoid oddCycle
    omega
  have back := shift_reverse a (cycleStep a d) room.le rfl
  have oddCycle := addTwo G r (show 11-d<11 by omega) x y freshX freshY xy edge
    (cycleStep a d) last (back ▸ first)
  have enough : 11≤11-d+3 := by
    by_contra! falls
    exact shorter (11-d+3) (by omega) falls oddCycle
  have notOne : d≠1 := by
    intro eq
    rw [eq] at oddCycle
    exact avoid oddCycle
  omega

theorem against_double_attachment {n : Nat} (G : Graph n) (r : Rim G 11)
    (shorter : MissingShorterOdd G 11) (avoid : ¬G.ContainsCycle 13)
    (x y : Fin n) (freshX : outside r x) (freshY : outside r y)
    (anchored : (touches r x).Nonempty) (twoY : 2≤(touches r y).card) :
    G.adj x y=false := by
  cases edge : G.adj x y
  · rfl
  exfalso
  have xy : x≠y := by
    intro same
    subst y
    exact Bool.false_ne_true ((G.loopless _).symm.trans edge)
  obtain ⟨a,ha⟩ := anchored
  obtain ⟨b,hb,nextB⟩ := directed_contacts G r shorter y freshY twoY
  obtain ⟨d,first⟩ := (idx_bijection a).2 b
  change cycleStep a d.val=b at first
  have gap := gap_of_adjacent G r shorter avoid x y freshX freshY xy edge
    a ha d.isLt (first.symm ▸ hb)
  have second : cycleStep a (d.val+2)=cycleStep b 2 := by rw [←first,cycleStep_add]
  have step := gap_of_adjacent G r shorter avoid x y freshX freshY xy edge
    a ha (show d.val+2<11 by omega) (second.symm ▸ nextB)
  omega

set_option pp.fullNames true in
#check @against_double_attachment
#print axioms against_double_attachment

end Erdos556External.C13DoubleEleven
