module
public meta import Lean.PrivateName
import all C13CliqueSixLongBudget
import all C13HamiltonianBipartiteRemainder

/-! Christian Hissibini, private. When an eleven-edge return has two
marked ends, their clique attachments are disjoint and cost at most six. -/
namespace Erdos556External.C13SixEndsDebit

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongRows C13CliqueSixLongBudget
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "endpointSixBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))
macro "endpointSixSolo%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianBipartiteRemainder
    `Erdos556External.C13HamiltonianBipartiteRemainder.solo))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

def cap (p j : Nat) : Nat :=
  (if j=2 then 2 else if j=1 then 7 else 8)+4*j-(if p=11 ∧ j=2 then 4 else 0)

private theorem distinct_attachments (M : Shortest G f 6) (short : M.length=11) (avoid : ¬G.ContainsCycle 13) :
    Disjoint (attachments G f M.route.x) (attachments G f M.route.y) := by
  apply Finset.disjoint_left.mpr
  intro a hx hy
  let P : On (relation G) M.length M.route.x M.route.y (Set.range M.route.path.vertex) :=
    ⟨M.route.path,fun i=>⟨i,rfl⟩⟩
  let Q := (endpointSixSolo%) G (f a)
  have apart : Disjoint (Set.range M.route.path.vertex) ({f a}:Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    rintro v ⟨i,rfl⟩ same
    exact M.route.exterior i ⟨a,same.symm⟩
  have made := closes G (connect P Q apart (attached hy)) ((G.symm _ _).trans (attached hx))
  exact avoid (by simpa [short] using made)

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (avoid : ¬G.ContainsCycle 13)
    (each : ∀ x∈pathSet M,(attachments G f x).card≤5) :
    (∑ x∈pathSet M,(attachments G f x).card)≤cap M.length (ends M) := by
  classical
  let P := pathSet M
  let L := P.filter (fun x=>0<(attachments G f x).card)
  let j := ends M
  have firsts := C13CliqueSixPathContacts.paid M long
  have marks := C13CliqueSixPathContacts.marked_ends M long
  have budget := (endpointSixBill%) P each
  by_cases hard : M.length=11 ∧ j=2
  · obtain ⟨len,double⟩ := hard
    have exactCap : cap M.length j=6 := by simp [cap,len,double]
    have multiple : 2≤(attachments G f M.route.x).card ∧ 2≤(attachments G f M.route.y).card := by
      unfold j ends at double
      split at double <;> split at double <;> omega
    have ne : M.route.x≠M.route.y := by
      intro eq
      have law := M.route.path.first.trans (eq.trans M.route.path.last.symm)
      have vals := congrArg Fin.val (M.route.path.injective law)
      change 0=M.length at vals
      omega
    have memX : M.route.x∈L := by
      refine Finset.mem_filter.mpr ⟨(in_path M _).mpr ⟨0,M.route.path.first⟩,?_⟩
      have := multiple.1
      omega
    have memY : M.route.y∈L := by
      refine Finset.mem_filter.mpr ⟨(in_path M _).mpr ⟨Fin.last M.length,M.route.path.last⟩,?_⟩
      have := multiple.2
      omega
    have live : L=({M.route.x,M.route.y} : Finset (Fin n)) := by
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨memX,Finset.singleton_subset_iff.mpr memY⟩)
      rw [Finset.card_pair ne]
      exact le_trans firsts (by simp [j] at double; simp [double])
    have sum : (∑ x∈P,(attachments G f x).card)=∑ x∈L,(attachments G f x).card := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      split <;> omega
    change (∑ x∈P,(attachments G f x).card)≤cap M.length j
    rw [sum,live,exactCap,Finset.sum_insert (by simpa using ne),Finset.sum_singleton]
    have count := Finset.card_union_of_disjoint (distinct_attachments M len avoid)
    have finite := Finset.card_le_univ ((attachments G f M.route.x)∪(attachments G f M.route.y))
    rw [Fintype.card_fin] at finite
    omega
  change (∑ x∈P,(attachments G f x).card)≤cap M.length j
  unfold cap
  rw [ite_eq_right hard,Nat.sub_zero]
  change (∑ x∈P,(attachments G f x).card)≤L.card+4*(marked G f P).card at budget
  change L.card≤(if j=2 then 2 else if j=1 then 7 else 8) at firsts
  change (marked G f P).card≤j at marks
  omega

#print axioms paid
end Erdos556External.C13SixEndsDebit
