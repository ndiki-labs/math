module
import all OddContactBound

namespace Erdos556External.C15RimSupport
open RamseyC9
open OddContactPath (Fresh Rim single pair weight TriangleFree)
open OddContactBound (sum sum_floor)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L c)

noncomputable def rebate (A : Finset (Fin n)) := ∑ x∈A,(c/4-weight R x)
noncomputable def score (A : Finset (Fin n)) := 2*sum R A+rebate R A

theorem refund {A B : Finset (Fin n)} (inside : B⊆A)
    {g : Nat} (each : ∀ x∈B,g≤c/4-weight R x) : B.card*g≤rebate R A := by
  unfold rebate
  calc
    _ = ∑ _∈B,g := by simp [smul_eq_mul]
    _ ≤ ∑ x∈B,(c/4-weight R x) := Finset.sum_le_sum each
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg inside (fun _ _ _=>Nat.zero_le _)

#print axioms refund
end Erdos556External.C15RimSupport



namespace Erdos556External.C15RimSupport
open RamseyC9
open OddContactPath (Fresh Rim single pair weight TriangleFree)
open OddContactBound (Trail longest sum cutoff)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {n c : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L c) (tri : TriangleFree G L)
include tri in
theorem oriented (A : Finset (Fin n)) (nonempty : A.Nonempty)
    (fresh : ∀ x∈A,Fresh R x) (high : ∀ z∈A,cutoff c≤weight R z) :
    ∃ x P,Trail R A x P ∧ (∀ y Q,Trail R A y Q→Q.length≤P.length) ∧
      ((A∩P.toFinset).card=2 → sum R (A∩P.toFinset)≤2*weight R x) := by
  obtain ⟨x,P,T,top⟩:=longest R A nonempty fresh
  by_cases paid : (A∩P.toFinset).card=2 → sum R (A∩P.toFinset)≤2*weight R x
  · exact ⟨x,P,T,top,paid⟩
  push Not at paid
  obtain ⟨size,miss⟩:=paid
  obtain ⟨tail,rfl⟩:=T.shape
  obtain ⟨y,hy,more⟩ : ∃ y∈A∩(x::tail).toFinset,weight R x<weight R y := by
    by_contra no
    push Not at no
    have h:=OddContactBound.sum_cap R no
    rw [size] at h
    omega
  obtain ⟨ya,yp⟩:=Finset.mem_inter.mp hy
  have neq : y≠x := by intro same;rw [same] at more;omega
  have absent : ¬G.Adj x y := by
    intro edge
    have bound:=pair R tri (fresh _ T.start) (fresh _ ya) edge
    have a:=high _ T.start
    have b:=high _ ya
    unfold cutoff at a b
    omega
  have yin : y∈tail := (List.mem_cons.mp (List.mem_toFinset.mp yp)).resolve_left neq
  have width : tail.length≤2 := by
    have bound:=T.many
    rw [size,List.length_cons] at bound
    omega
  obtain ⟨z,shape⟩ : ∃ z,tail=[z,y] := by
    cases tail with
    | nil => simp at yin
    | cons z rest =>
      have xz:= (List.isChain_cons_cons.mp T.chain).1
      have remain : y∈rest := (List.mem_cons.mp yin).resolve_left
        (fun eq=>absent (eq.symm ▸ xz))
      cases rest with
      | nil => simp at remain
      | cons v vs =>
        simp only [List.length_cons] at width
        have eq : vs=[] := List.eq_nil_of_length_eq_zero (by omega)
        subst vs
        exact ⟨z,by rw [List.mem_singleton.mp remain]⟩
  subst tail
  have reverseSet : [y,z,x].toFinset=[x,z,y].toFinset := by
    ext v
    simp [or_comm,or_left_comm,or_assoc]
  have rev : Trail R A y [y,z,x] := by
    have facts := List.isChain_cons_cons.mp T.chain
    have nd := T.nodup
    refine ⟨ya,⟨_,rfl⟩,?_,?_,?_,T.short,?_⟩
    · exact (List.nodup_reverse.mpr nd)
    · intro a ha
      exact T.clean a (List.mem_toFinset.mp (reverseSet ▸ List.mem_toFinset.mpr ha))
    · exact List.isChain_cons_cons.mpr ⟨G.symmetric (List.isChain_cons_cons.mp facts.2).1,
        List.isChain_cons_cons.mpr ⟨G.symmetric facts.1,by simp⟩⟩
    rw [reverseSet]
    exact T.many
  refine ⟨y,[y,z,x],rev,top,?_⟩
  intro sz
  rw [reverseSet]
  have noZ : z∉A := by
    intro za
    have bound:=pair R tri (fresh _ T.start) (fresh _ za) (List.isChain_cons_cons.mp T.chain).1
    have a:=high _ T.start
    have b:=high _ za
    unfold cutoff at a b
    omega
  rw [←size]
  apply OddContactBound.sum_cap
  intro a ha
  obtain ⟨hA,hP⟩:=Finset.mem_inter.mp ha
  have h : a=x ∨ a=z ∨ a=y := by simpa using hP
  rcases h with rfl|rfl|rfl
  · exact Nat.le_of_lt more
  · exact (noZ hA).elim
  exact Nat.le_refl _

#print axioms oriented
end Erdos556External.C15RimSupport
