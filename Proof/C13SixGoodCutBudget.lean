module
public meta import Lean.PrivateName
import all C13SixGoodCutContacts

/-! Christian Hissibini, private. Pay for the actual off-path rows
with the loss forced by the vertices retained in a dense cut. -/
namespace Erdos556External.C13SixGoodCutBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongRows C13CliqueSixOffRows C13SixGoodCut C13SixGoodCutContacts
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "slotPaid%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixOffContacts name.getId))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private theorem rows_only (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    (∑ x∈W,(slots M x).card)≤3*W.card+9 := by
  classical
  let A := W.filter (fun x=>4≤(slots M x).card)
  let B := W.filter (fun x=>5≤(slots M x).card)
  let S (i : Fin 4) := (slotPaid% Erdos556External.C13CliqueSixOffContacts.grouped) M W i
  have sub : A⊆((S 0∪S 1)∪S 2)∪S 3 := by
    intro x hx
    obtain ⟨xW,big⟩ := Finset.mem_filter.mp hx
    obtain ⟨g,shape⟩ := shape M long (out x xW) (off x xW) big
    obtain ⟨coverage,count⟩ := (slotPaid% Erdos556External.C13CliqueSixOffContacts.exact_shape) M long shape
    have member : x∈S g := Finset.mem_filter.mpr ⟨xW,by omega,coverage⟩
    fin_cases g
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ member))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ member))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ member)
    exact Finset.mem_union_right _ member
  have track (i : Fin 4) : (S i).card≤2 :=
    (slotPaid% Erdos556External.C13CliqueSixOffContacts.capped) M long W out off i
  have four := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have three := Finset.card_union_le (S 0∪S 1) (S 2)
  have two := Finset.card_union_le (S 0) (S 1)
  have aSize : A.card≤8 := by
    have := track 0
    have := track 1
    have := track 2
    have := track 3
    omega
  have bSize : B.card≤1 := (slotPaid% Erdos556External.C13CliqueSixOffContacts.five_cap) M long W out off
  have point (x : Fin n) (hx : x∈W) : (slots M x).card≤3+(if 4≤(slots M x).card then 1 else 0)+
      (if 5≤(slots M x).card then 1 else 0) := by
    have cap := at_most_five M long (out x hx) (off x hx)
    split <;> split <;> omega
  have pay := Finset.sum_le_sum (s:=W) point
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at pay
  change _≤W.card*3+A.card+B.card at pay
  rw [Nat.mul_comm W.card 3] at pay
  omega

theorem opposite_shores {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6) (long : 11≤M.length)
    (fresh : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (avoid : ¬G.ContainsCycle 13) :
    (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+
      min (kept G C.A C.B C.t).card (kept G C.B C.A C.s).card ≤ 4*W.card+9 := by
  classical
  let A := kept G C.A C.B C.t
  let B := kept G C.B C.A C.s
  let U := W.filter (fun x=>0<(attachments G f x).card)
  have aW : A⊆W := fun _ h=>good_subset C (Finset.mem_union_left B h)
  have bW : B⊆W := fun _ h=>good_subset C (Finset.mem_union_right A h)
  have uW : U⊆W := Finset.filter_subset _ _
  have dis : Disjoint A U ∨ Disjoint B U := by
    by_cases left : Disjoint A U
    · exact Or.inl left
    rw [Finset.disjoint_left] at left
    push Not at left
    obtain ⟨x,xA,xU⟩ := left
    right
    apply Finset.disjoint_left.mpr
    intro y yB yU
    exact opposite_live_impossible C M long fresh avoid xA yB
      (Finset.mem_filter.mp xU).2 (Finset.mem_filter.mp yU).2
  have lost : U.card+min A.card B.card≤W.card := by
    rcases dis with a|b
    · have total := Finset.card_union_of_disjoint a
      have fit := Finset.card_le_card (Finset.union_subset aW uW)
      have := min_le_left A.card B.card
      omega
    have total := Finset.card_union_of_disjoint b
    have fit := Finset.card_le_card (Finset.union_subset bW uW)
    have := min_le_right A.card B.card
    omega
  have base := rows_only M long W fresh off
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  change (∑ x∈W,(slots M x).card)+U.card+min A.card B.card≤4*W.card+9
  omega

#print axioms opposite_shores
end Erdos556External.C13SixGoodCutBudget
