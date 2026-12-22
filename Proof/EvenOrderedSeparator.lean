module

import all EvenSeparatorInsertion

/-! Private Erdős #556 collaboration under Christian Hissibini.
An ordered list of separator vertices can use different majority margins. -/
namespace Erdos556External.EvenOrderedSeparator

open RamseyC9 Finset EvenSeparatorInsertion
set_option autoImplicit false

theorem insert_ranked {n r : Nat} (G : Graph n) (A : Finset (Fin n))
    (R : RimIn G A A.card) (positive : 1≤A.card) (B : Fin r↪Fin n)
    (outside : ∀ i,B i∉A)
    (room : ∀ i,2*(missed G A (B i)).card+i.val<A.card) :
    Nonempty (RimIn G (A∪univ.map B) (A.card+r)) := by
  classical
  let P (q : Nat) := (univ.filter (fun i : Fin r=>i.val<q)).map B
  have member (q : Nat) (w : Fin n) : w∈P q ↔ ∃ i : Fin r,i.val<q ∧ B i=w := by
    simp [P,mem_map,mem_filter]
  have empty : P 0=∅ := by
    ext w
    simp [member]
  have new (q : Nat) (low : q<r) : B ⟨q,low⟩∉P q := by
    intro h
    obtain ⟨i,ineq,eq⟩ := (member _ _).mp h
    have same := congrArg Fin.val (B.injective eq)
    change i.val=q at same
    omega
  have extend (q : Nat) (low : q<r) : P (q+1)=insert (B ⟨q,low⟩) (P q) := by
    ext w
    rw [member,mem_insert,member]
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases listed : i.val<q
      · exact Or.inr ⟨i,listed,rfl⟩
      exact Or.inl (congrArg B (Fin.ext (show i.val=q by omega)))
    rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨⟨q,low⟩,Nat.lt_succ_self q,rfl⟩
    exact ⟨i,by omega,rfl⟩
  have walk : ∀ q, q≤r → (P q).card=q ∧
      Nonempty (RimIn G (A∪P q) (A.card+q)) := by
    intro q
    induction q with
    | zero =>
      intro _
      rw [empty]
      simpa using (show Nonempty (RimIn G A A.card) from ⟨R⟩)
    | succ q ih =>
      intro fit
      have low : q<r := by omega
      have next := extend q low
      obtain ⟨size,⟨C⟩⟩ := ih (by omega)
      let t : Fin r := ⟨q,low⟩
      refine ⟨by rw [next,card_insert_of_notMem (new q low),size],?_⟩
      have fresh : B t∉A∪P q := fun h=>(mem_union.mp h).elim (outside t) (new q low)
      have enough : 2*(missed G (A∪P q) (B t)).card<A.card+q := by
        have bound := missed_union_le G A (P q) (B t)
        have permitted := room t
        change 2*(missed G A (B t)).card+q<A.card at permitted
        omega
      obtain ⟨newRim⟩ := insert_majority G (A∪P q) C (by omega) (B t) fresh enough
      have support : insert (B t) (A∪P q)=A∪P (q+1) := by
        rw [next]
        ext w
        simp [t,or_left_comm]
      rw [support,Nat.add_assoc] at newRim
      exact ⟨newRim⟩
  have full : P r=univ.map B := by
    ext w
    rw [member,mem_map]
    simp
  simpa only [full] using (walk r (le_refl _)).2

#print axioms insert_ranked
end Erdos556External.EvenOrderedSeparator
