module
import all C13SevenEightPentagonCuts

/-! Christian Hissibini, private. Every heavy cut occupies both endpoints
of a matching edge. A different cut of size at least seven cannot use
either endpoint. -/
namespace Erdos556External.C13HeavyPentagonPacking

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C13PentagonCutMatching (count symmetric count_at_most_ten)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private def heavy {n t : Nat} {G : Graph n} (family : Fin t→Rim G 5) : Graph t where
  adj i j := decide (i≠j ∧ 8≤count (family i) (family j))
  loopless i := by simp
  symm i j := by
    rw [symmetric (family i) (family j)]
    by_cases same : i=j
    · subst j
      rfl
    simp [same,Ne.symm same]

theorem budget {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) :
    ∃ h≤t/2,
      (∑ i : Fin t,∑ j∈Finset.univ.erase i,count (family i) (family j))≤
        6*(t*(t-1))+8*h+(t-2*h)*(t-2*h-1) := by
  classical
  let H := heavy family
  let untouched := Finset.univ.filter (fun i=>H.degree i=0)
  let select (i : Fin t) := Finset.univ.filter (fun j=>H.adj i j=true)
  have order (i : Fin t) : (select i).card=H.degree i := C12AnchorCutBudget.whole H i
  have witness {i j : Fin t} (hj : j∈select i) : i≠j ∧ 8≤count (family i) (family j) :=
    of_decide_eq_true (Finset.mem_filter.mp hj).2
  have single (i : Fin t) : H.degree i≤1 := by
    by_contra! many
    have number := order i
    obtain ⟨j,hj,k,hk,apart⟩ := Finset.one_lt_card.mp (by omega : 1<(select i).card)
    have first := witness hj
    have second := witness hk
    exact apart (C13SevenEightPentagonCuts.screened G family shorter avoid separate
      first.1 second.1 first.2 (by omega))
  have degrees : (∑ i,H.degree i)=2*H.edgeCount := by
    have sum := H.degree_sum (List.finRange t)
    rw [H.edgeCountIn_finRange] at sum
    rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
    exact sum
  have places (i : Fin t) : H.degree i+(if i∈untouched then 1 else 0)=1 := by
    have one := single i
    by_cases zero : H.degree i=0
    · simp [untouched,zero]
    simp only [untouched,Finset.mem_filter,Finset.mem_univ,true_and,ite_eq_right zero,Nat.add_zero]
    omega
  have exactly : (∑ i : Fin t,(H.degree i+(if i∈untouched then 1 else 0)))=(∑ _i : Fin t,(1 : Nat)) :=
    Finset.sum_congr rfl (fun i _=>places i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Finset.card_univ,Fintype.card_fin,degrees] at exactly
  have state : 2*H.edgeCount+untouched.card=t := by
    have eq : Finset.univ.filter (fun i=>i∈untouched)=untouched := by ext i;simp
    rwa [eq] at exactly
  have record {i j : Fin t} (ij : i≠j) (occupied : i∉untouched)
      (light : H.adj i j≠true) : count (family i) (family j)≤6 := by
    have pos : 0<(select i).card := by
      have evidence := order i
      have nonzero : H.degree i≠0 := fun hz=>occupied (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)
      omega
    obtain ⟨k,hk⟩ := Finset.card_pos.mp pos
    have high := witness hk
    by_contra! middle
    have same := C13SevenEightPentagonCuts.screened G family shorter avoid separate high.1 ij high.2 middle
    exact light (same ▸ (Finset.mem_filter.mp hk).2)
  let bonus (i j : Fin t) : Nat := if H.adj i j=true then 1 else 0
  let spare (i j : Fin t) : Nat := if i∈untouched ∧ j∈untouched then 1 else 0
  have charge {i j : Fin t} (ij : i≠j) :
      count (family i) (family j)≤6+4*bonus i j+spare i j := by
    by_cases wide : H.adj i j=true
    · have ten := count_at_most_ten G (family i) (family j) shorter (separate ij)
      simp only [bonus,ite_eq_left wide]
      omega
    by_cases both : i∈untouched ∧ j∈untouched
    · have narrow : ¬8≤count (family i) (family j) := fun h=>wide (decide_eq_true ⟨ij,h⟩)
      simp only [bonus,ite_eq_right wide,spare,ite_eq_left both]
      omega
    have six : count (family i) (family j)≤6 := by
      by_cases atI : i∈untouched
      · rw [symmetric (family i) (family j)]
        exact record ij.symm (fun atJ=>both ⟨atI,atJ⟩) (by rwa [H.symm])
      exact record ij atI wide
    omega
  have bonuses (i : Fin t) : (∑ j∈Finset.univ.erase i,bonus i j)=H.degree i := by
    have split := Finset.sum_erase_add (s:=Finset.univ) (bonus i) (Finset.mem_univ i)
    have zero : bonus i i=0 := by simp [bonus,H.loopless]
    rw [zero,Nat.add_zero] at split
    rw [split,←C12AnchorCutBudget.whole H i]
    unfold C12AnchorCutBudget.hits
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  have spares (i : Fin t) : (∑ j∈Finset.univ.erase i,spare i j)=
      if i∈untouched then untouched.card-1 else 0 := by
    by_cases untouchedI : i∈untouched
    · have eq : (Finset.univ.erase i).filter (fun j=>i∈untouched ∧ j∈untouched)=untouched.erase i := by
        ext x
        simp [untouchedI,Finset.mem_filter,Finset.mem_erase,and_left_comm]
      unfold spare
      rw [←Finset.sum_filter,eq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
        Finset.card_erase_of_mem untouchedI,ite_eq_left untouchedI]
    simp [spare,untouchedI]
  have rowPay (i : Fin t) :
      (∑ j∈Finset.univ.erase i,count (family i) (family j))≤
        6*(t-1)+4*H.degree i+(if i∈untouched then untouched.card-1 else 0) := by
    have pay := Finset.sum_le_sum (s:=Finset.univ.erase i)
      (fun j hj=>charge (Finset.mem_erase.mp hj).1.symm)
    have quad (x : Nat) : 4*x=x+x+(x+x) := by omega
    simp only [Finset.sum_add_distrib,quad] at pay
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin,bonuses,spares,Nat.mul_comm (t-1)] at pay
    omega
  have overall := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>rowPay i)
  have quad (x : Nat) : 4*x=x+x+(x+x) := by omega
  simp only [quad,Finset.sum_add_distrib] at overall
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,degrees,
    ←Finset.sum_filter] at overall
  have eq : Finset.univ.filter (fun i=>i∈untouched)=untouched := by ext i;simp
  rw [eq,Finset.sum_const,Nat.nsmul_eq_mul] at overall
  have reorder : t*(6*(t-1))=6*(t*(t-1)) := by rw [←Nat.mul_assoc,Nat.mul_comm t 6,Nat.mul_assoc]
  rw [reorder,show untouched.card=t-2*H.edgeCount by omega] at overall
  exact ⟨H.edgeCount,by omega,by omega⟩

#print axioms budget
end Erdos556External.C13HeavyPentagonPacking
