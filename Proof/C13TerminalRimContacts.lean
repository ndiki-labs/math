module
import all C13ExteriorRimSplice
import all C12SpokeNormalization

/-! Christian Hissibini, private. Attachment collapse on a terminal
bipartition shore from C13-MAILLES7-5-COUPES. The paths live on a
labelled induced restriction of the actual exterior of the rim. -/
namespace Erdos556External.C13TerminalRimContacts

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13RimExterior C13ShortestOddRim
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false

theorem coincide {n k m : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (f : Fin m ↪ Fin (n-k)) (odd : k%2=1) (small : k≤11)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin m}
    (routes : ∀ l,13-k≤l → l≤10 → l%2=0 →
      Nonempty ((relation (E.graph.induced f f.injective)).SimplePath l x y))
    {a b : Fin k} (xAt : a∈touches r (E.label (f x))) (yAt : b∈touches r (E.label (f y))) :
    a=b := by
  apply Classical.byContradiction
  intro apart
  have forbid {u v : Fin (n-k)} (c : Fin k) (d : Nat) (fit : d<k)
      (parity : d%2=1) (positive : 1≤d)
      (move : cycleStep c d∈touches r (E.label u))
      (finish : c∈touches r (E.label v))
      (P : (relation E.graph).SimplePath (11-d) u v) : False := by
    have cycle := C13ExteriorRimSplice.along_exterior G r E fit c P move finish
    have length : d+1+(11-d)+1=13 := by omega
    rw [length] at cycle
    exact avoid cycle
  obtain ⟨d,move⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a d.val=b at move
  have positive : 0<d.val := by
    by_contra! no
    have zero : d.val=0 := by omega
    rw [zero] at move
    have origin : cycleStep a 0=a := by
      apply Fin.ext
      change (a.val+0)%k=a.val
      simp [Nat.mod_eq_of_lt a.isLt]
    exact apart (origin.symm.trans move)
  have lift (l : Nat) (lo : 13-k≤l) (hi : l≤10) (p : l%2=0) :
      Nonempty ((relation E.graph).SimplePath l (f x) (f y)) := by
    obtain ⟨P⟩ := routes l lo hi p
    exact ⟨RamseyC9.Graph.SimplePath.liftInduced f f.injective P⟩
  by_cases parity : d.val%2=1
  · have bound : d.val+2≤k := by have := d.isLt;omega
    obtain ⟨P⟩ := lift (11-d.val) (by omega) (by omega) (by omega)
    exact forbid a d.val d.isLt parity (by omega) (move.symm ▸ yAt) xAt P.reverse
  have back := shift_reverse a b d.isLt.le move.symm
  have dApart : k-d.val<k := by omega
  have dOdd : (k-d.val)%2=1 := by have := d.isLt;omega
  have bound : (k-d.val)+2≤k := by have := d.isLt;omega
  obtain ⟨P⟩ := lift (11-(k-d.val)) (by omega) (by omega) (by omega)
  exact forbid b (k-d.val) dApart dOdd (by omega) (back ▸ xAt) yAt P

theorem good_shore {n k m : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (f : Fin m ↪ Fin (n-k)) (odd : k%2=1) (large : 5≤k) (small : k≤11)
    (shorter : MissingShorterOdd G k) (avoid : ¬G.ContainsCycle 13) (U : Finset (Fin m))
    (routes : ∀ x∈U,∀ y∈U,x≠y → ∀ l,13-k≤l → l≤10 → l%2=0 →
      Nonempty ((relation (E.graph.induced f f.injective)).SimplePath l x y)) :
    ∃ S : Finset (Fin k),S.card≤2 ∧ (∀ x∈U,touches r (E.label (f x))⊆S) ∧
      (∑ x∈U,E.contact (f x))≤U.card+(if U.card=1 then 1 else 0) := by
  classical
  let marks (x : Fin m) := touches r (E.label (f x))
  let attached := U.filter (fun x=>(marks x).Nonempty)
  have cap (x : Fin m) : (marks x).card≤2 := E.cap odd large shorter (f x)
  have bill : (∑ x∈U,E.contact (f x))=∑ x∈attached,(marks x).card := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) (by
      intro x inside outside
      have none : ¬(marks x).Nonempty := fun h=>outside (Finset.mem_filter.mpr ⟨inside,h⟩)
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp none))
  by_cases many : 2≤attached.card
  · obtain ⟨x,hx,y,hy,apart⟩ := Finset.one_lt_card.mp (by omega : 1<attached.card)
    obtain ⟨a,xAt⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b,yAt⟩ := (Finset.mem_filter.mp hy).2
    have xU := (Finset.mem_filter.mp hx).1
    have yU := (Finset.mem_filter.mp hy).1
    have same : a=b := coincide G r E f odd small avoid (routes x xU y yU apart) xAt yAt
    have all (z : Fin m) (hz : z∈U) : marks z⊆{a} := by
      intro c cAt
      apply Finset.mem_singleton.mpr
      by_cases oppose : z=x
      · subst z
        exact (coincide G r E f odd small avoid (routes x xU y yU apart) cAt yAt).trans same.symm
      exact coincide G r E f odd small avoid (routes z hz x xU oppose) cAt xAt
    refine ⟨{a},by simp,all,?_⟩
    have each (z : Fin m) (hz : z∈U) : E.contact (f z)≤1 := by
      change (marks z).card≤1
      exact (Finset.card_le_card (all z hz)).trans (by simp)
    have total := Finset.sum_le_sum (s:=U) each
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
    omega
  by_cases none : attached=∅
  · refine ⟨∅,by simp,?_,?_⟩
    · intro x hx a atX
      have marker : x∈attached := Finset.mem_filter.mpr ⟨hx,⟨a,atX⟩⟩
      rw [none] at marker
      exact (Finset.notMem_empty x marker).elim
    rw [bill,none,Finset.sum_empty]
    exact Nat.zero_le _
  have one : attached.card=1 := by
    have positive : 0<attached.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr none)
    omega
  obtain ⟨x,equal⟩ := Finset.card_eq_one.mp one
  refine ⟨marks x,cap x,?_,?_⟩
  · intro y hy a atY
    have marker : y∈attached := Finset.mem_filter.mpr ⟨hy,⟨a,atY⟩⟩
    rw [equal,Finset.mem_singleton] at marker
    exact marker ▸ atY
  rw [bill,equal,Finset.sum_singleton]
  have length : attached.card≤U.card := Finset.card_le_card (Finset.filter_subset _ _)
  split <;> have capX := cap x <;> omega

set_option pp.fullNames true in
#check @good_shore
#print axioms coincide
#print axioms good_shore

end Erdos556External.C13TerminalRimContacts
