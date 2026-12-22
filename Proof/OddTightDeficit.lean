module
import all OddTightRate

namespace Erdos556External.OddContactTight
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

private def Tall {c : Nat} (A : Finset (Fin n)) (P : List (Fin n)) :=
  P.Nodup ∧ (∀ z∈P,z∈A) ∧ P.IsChain G.Adj ∧ P.length≤c

theorem sparse (lo : 17≤c) (A : Finset (Fin n)) (nonempty : A.Nonempty)
    (fresh : ∀ x∈A,Fresh R x) (high : ∀ x∈A,c/4≤weight R x) :
    ∃ x∈A, (A.filter (fun y=>G.Adj x y)).card≤3 := by
  classical
  let pred (l : Nat) := ∃ P : List (Fin n), Tall (G:=G) (c:=c) A P ∧ P.length=l
  obtain ⟨v,hv⟩:=nonempty
  have start : pred 1 := ⟨[v],⟨by simp,by simp [hv],by simp,by simp;omega⟩,rfl⟩
  obtain ⟨P,⟨nd,inside,chain,room⟩,eq⟩:=Nat.findGreatest_spec (P:=pred) (n:=c) (by omega : 1≤c) start
  have short : P.length≤4 := by
    have pay : sum R P.toFinset≤c:=OddContactPath.bound R P nd
      (fun x hx=>fresh x (inside x hx)) chain room
    have tax := (sum_floor R (A:=P.toFinset) (fun x hx=>high x (inside x (List.mem_toFinset.mp hx)))).trans pay
    rw [List.toFinset_card_of_nodup nd] at tax
    by_contra exceed
    have h:=Nat.mul_le_mul_right (c/4) (by omega : 5≤P.length)
    omega
  have pos : 1≤P.length := eq.symm ▸ Nat.le_findGreatest (P:=pred) (by omega) start
  cases P with
  | nil => simp at pos
  | cons x tail =>
    refine ⟨x,inside x List.mem_cons_self,?_⟩
    have inc : A.filter (fun y=>G.Adj x y)⊆tail.toFinset := by
      intro y hy
      obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
      have diff : y≠x:=by rintro rfl;exact G.loopless _ link
      by_contra absence
      have miss : y∉x::tail := fun h=> (List.mem_cons.mp h).elim diff (fun hit=>absence (List.mem_toFinset.mpr hit))
      have better : pred (x::tail).length.succ := by
        refine ⟨y::x::tail,⟨List.nodup_cons.mpr ⟨miss,nd⟩,?_,List.isChain_cons_cons.mpr
          ⟨G.symmetric link,chain⟩,?_⟩,rfl⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|old
          · exact mem
          exact inside z old
        · rw [List.length_cons]
          omega
      have bad := Nat.le_findGreatest (P:=pred) (n:=c) (by omega) better
      omega
    have le := Finset.card_le_card inc
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mp nd).2] at le
    rw [List.length_cons] at short
    omega

theorem lower (tri : TriangleFree G L) (lo : 17≤c) (stock : 2*(c/4)+7≤d)
    (E : Finset (Fin n)) (nonempty : E.Nonempty) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    d-c/4-4≤rebate R E := by
  let A:=E.filter (fun x=>c/4≤weight R x)
  obtain ⟨x,hx,cap⟩ : ∃ x∈E,(A.filter (fun y=>G.Adj x y)).card≤3 := by
    by_cases active : A.Nonempty
    · obtain ⟨x,xa,limit⟩:=sparse R lo A active
        (fun x hx=>fresh x (Finset.mem_filter.mp hx).1) (fun _ h=>(Finset.mem_filter.mp h).2)
      exact ⟨x,(Finset.mem_filter.mp xa).1,limit⟩
    obtain ⟨x,xe⟩:=nonempty
    exact ⟨x,xe,by simp [Finset.not_nonempty_iff_eq_empty.mp active]⟩
  let N := E.filter (fun y=>G.Adj x y)
  have deg : d≤weight R x+N.card := degree x hx
  by_cases big : c/4+2≤weight R x
  · let g := weight R x-c/4-1
    have pay : N.card*g≤rebate R E := by
      apply refund R (Finset.filter_subset _ _)
      intro y hy
      obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
      have lim:=pair R tri (fresh x hx) (fresh y mem) link
      unfold g
      omega
    have limit:=single R tri (fresh x hx).1
    have tax:=product (by omega : 1≤N.card) (by unfold g;omega : 1≤g)
    unfold g at *
    omega
  have pay : (N\A).card*1≤rebate R E := by
    apply refund R (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    intro y hy
    obtain ⟨mem,out⟩:=Finset.mem_sdiff.mp hy
    have below : ¬c/4≤weight R y := fun ge=>out (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,ge⟩)
    omega
  have bound : (N∩A).card≤3 := by
    refine (Finset.card_le_card ?_).trans cap
    intro y hy
    obtain ⟨mem,inA⟩:=Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨inA,(Finset.mem_filter.mp mem).2⟩
  have := Finset.card_sdiff_add_card_inter N A
  omega

#print axioms lower
end Erdos556External.OddContactTight
