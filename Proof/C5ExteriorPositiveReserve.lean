module
public meta import Lean.PrivateName
import all C5DegreeEight

/-! The matching argument used at a degree-eight anchor actually
requires only seven positive rows, at most two singles, and three
active shore vertices. It applies unchanged to other degrees. -/
namespace Erdos556External.C5ExteriorPositiveReserve

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5ArrangeMatching
set_option autoImplicit false

macro "positiveReserve%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5DegreeEight name.getId))

theorem excluded {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin n), U.card=9 → ¬UniqueNeighbour (relation G) U)
    (aThree : (active G v).card=3)
    (pSeven : (exterior G v \ zeroRows G v).card=7)
    (few : (singleRows G v).card≤2) : False := by
  classical
  let H := relation G
  let N := near G v
  let A := active G v
  let E := exterior G v
  let Z := zeroRows G v
  let L := singleRows G v
  let M := multiple G v
  let P := E\Z
  have away (x : Fin n) (hx : x∈E) : v≠x ∧ ¬H.Adj v x := by
    have notIn := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun eq=>notIn (eq ▸ Finset.mem_insert_self _ _),
      fun link=>notIn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,link⟩))⟩
  let used := L.biUnion (row G v)
  have support : used.card≤L.card := by
    have estimate := Finset.card_biUnion_le (s:=L) (t:=row G v)
    have each := Finset.sum_le_sum (s:=L) (fun x hx=>
      (C5ExteriorSingles.single_size G v x hx).le)
    simp at each
    exact estimate.trans each
  obtain ⟨a,ha,free⟩ : ∃ a∈A,a∉used := by
    by_contra! all
    have cap := Finset.card_le_card all
    change A.card=3 at aThree
    change L.card≤2 at few
    omega
  have noA (x : Fin n) (hx : x∈P) : ¬H.Adj a x := by
    have nearA : a∈N := (Finset.mem_sdiff.mp ha).1
    obtain ⟨outer,notZero⟩ := Finset.mem_sdiff.mp hx
    by_cases inM : x∈M
    · exact C5ExteriorSingles.multi_avoids_active_three G v avoid aThree inM ha
    intro edge
    have small : x∈L := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨outer,inM⟩,notZero⟩
    exact free (Finset.mem_biUnion.mpr ⟨x,small,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp nearA).2,H.symmetric edge⟩⟩)
  let S : Finset (Fin n) := {v,a}
  have va : v≠a := fun eq=>H.loopless a (eq ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
  have sTwo : S.card=2 := by simp [S,va]
  have disjoint : Disjoint S P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have one : x=v ∨ x=a := by simpa [S] using hx
    have out := (Finset.mem_sdiff.mp hy).1
    rcases one with h|h
    · exact (away v (h ▸ out)).1 rfl
    exact (away a (h ▸ out)).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
  have between (x : Fin n) (hx : x∈S) (y : Fin n) (hy : y∈P) : ¬H.Adj x y := by
    have one : x=v ∨ x=a := by simpa [S] using hx
    rcases one with rfl|rfl
    · exact (away y (Finset.mem_sdiff.mp hy).1).2
    exact noA y hy
  have nine : (S∪P).card=9 := by
    change P.card=7 at pSeven
    rw [Finset.card_union_of_disjoint disjoint,sTwo,pSeven]
  exact noMatching _ nine (C5ZeroAttachmentReserve.union_matching H S P
    (C5ZeroAttachmentReserve.two_vertices H S (by omega))
    ((positiveReserve% Erdos556External.C5DegreeEight.matching_positive) G v avoid few) between)

#print axioms excluded
end Erdos556External.C5ExteriorPositiveReserve
