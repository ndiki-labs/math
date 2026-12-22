module
import all TeamC48CutCheck
import all C48SplitAnchors
import all C48DiracTruncation
import all EvenSeparatorDeficit
import all EvenSeparatorCycles
import all EvenSeparatorUniform
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
Split the same paid cut budget between the missing pairs internal
to the shore and the missing shore–separator contacts. -/
namespace Erdos556External.TeamC48SplitPaid

open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion
open scoped Classical BigOperators
set_option autoImplicit false

private theorem vertex_missing {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n)
    (inside : x ∈ A) :
    A.card-1-(EdgeDeficitBudget.missing G).edgeCountIn A.toList ≤ G.degreeIn A.toList x := by
  let D := EdgeDeficitBudget.missing G
  have row := SelectedDegreeBudget.list_rows D A.toList [x] A.nodup_toList (by simp)
    (by intro y member; have eq : y=x := List.mem_singleton.mp member; exact eq.symm ▸ Finset.mem_toList.mpr inside)
  have limited : D.degreeIn A.toList x≤D.edgeCountIn A.toList := by simpa using row
  have split := EdgeDeficitBudget.degrees_partition G A.toList x
  rw [DominantColourDensity.distinct_other_count A.toList A.nodup_toList x
    (Finset.mem_toList.mpr inside),Finset.length_toList] at split
  change G.degreeIn A.toList x+D.degreeIn A.toList x=A.card-1 at split
  change A.card-1-D.edgeCountIn A.toList≤G.degreeIn A.toList x
  omega

private theorem transport {n : Nat} (A : List (Fin n)) (unique : A.Nodup) :
    A.toFinset.toList.Perm A := by
  apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList unique).mpr
  intro x
  simp

theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d r budget capB : Nat} {plans : List Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (verified : C48SplitCutNumbers.Valid A.length r S.length (d-S.length) budget plans)
    (right : G.edgeCountIn (S++B)≤capB)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G (A.length+r)) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  have onceSides := (List.nodup_append.mp once).1
  obtain ⟨one,two,apart⟩ := List.nodup_append.mp onceSides
  let U := A.toFinset
  let V := S.toFinset
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup one
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup two
  have sep : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    exact apart x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl
  obtain ⟨size,positive,stock,_count,rows⟩ := verified
  have internal (x : Fin n) (hx : x∈U) : d-S.length≤G.degreeIn U.toList x := by
    have source : x∈A := List.mem_toFinset.mp hx
    have low := degree x source
    have zero := CutEdgeBudget.degree_zero G B x (noCross x source)
    rw [G.degreeIn_append,G.degreeIn_append,zero,Nat.add_zero] at low
    have upper : G.degreeIn S x≤S.length := List.countP_le_length
    have moved : G.degreeIn U.toList x=G.degreeIn A x := (transport A one).countP_eq _
    rw [moved]
    omega
  apply EvenSeparatorDeficit.bound G A S B once noCross right
  by_contra! few
  unfold EvenSeparatorDeficit.deficit at few
  let D := EdgeDeficitBudget.missing G
  let j := D.edgeCountIn U.toList
  have same : j=D.edgeCountIn A := D.edgeCountIn_perm (transport A one)
  change D.edgeCountIn A + (∑ x∈V,(missed G U x).card)≤budget at few
  rw [←same] at few
  have jBudget : j≤budget := by omega
  have cross : (∑ x∈V,(missed G U x).card)≤budget-j := by omega
  have size' : 3≤U.card := by rwa [sizeU]
  have room : r≤V.card := by rwa [sizeV]
  let k := r-1
  have kEq : k+1=r := by dsimp [k];omega
  have localMinimum (x : Fin n) (hx : x∈U) :
      max (d-S.length) (A.length-1-j)≤G.degreeIn U.toList x := by
    have improved := vertex_missing G U x hx
    rw [sizeU] at improved
    exact Nat.max_le.mpr ⟨internal x hx,improved⟩
  have row := rows ⟨j,by omega⟩
  change C48SplitCutNumbers.Row A.length r S.length (d-S.length) j (budget-j) (plans[j]?.getD 0) at row
  unfold C48SplitCutNumbers.Row at row
  split at row
  · obtain ⟨missing,uniform⟩ := row
    have found := EvenSeparatorUniform.by_deficit (r := r) G U V size' sep room
      (by rwa [sizeU]) cross (by simpa only [sizeU,sizeV] using uniform)
    exact avoid (by simpa only [sizeU] using found)
  split at row
  · obtain ⟨base,initial,remaining⟩ := row
    have found := EvenSeparatorCycles.by_rank (k := k) G U V size' sep
      (by rwa [kEq]) localMinimum (by simpa only [sizeU] using base) cross
      (by simpa only [sizeV,kEq] using initial)
      (fun i lo hi=>by
        rw [sizeU,sizeV,kEq] at *
        exact remaining ⟨i,hi⟩ lo)
    exact avoid (by simpa only [sizeU,kEq] using found)
  split at row
  · obtain ⟨exactSize,three,shore,positiveDelta,enough,missed⟩ := row
    have minimum (x : Fin n) (hx : x∈A) : d≤G.degreeIn (A++S) x := by
      have low := degree x hx
      rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x hx),Nat.add_zero] at low
      exact low
    apply avoid
    exact C48DiracTruncation.cycle G A S onceSides stock exactSize three shore
      (by omega) minimum (cross.trans_lt missed)
  obtain ⟨pop,available,big,large,recruit,bridge,close,majority⟩ := row
  have found := C48SplitAnchors.by_rank (k:=k) G U V sep (by rwa [kEq]) pop
    (by rwa [kEq]) (by rwa [sizeU]) large localMinimum (by rfl) cross
    (fun i hi m hm bill=>by
      rw [sizeU,sizeV,kEq] at *
      exact recruit ⟨i,hi⟩ ⟨m,by omega⟩ bill)
    (fun i active hi=>bridge ⟨i,hi⟩ active)
    (fun h small=>by
      have rule := close ⟨h,by omega⟩
      rw [sizeU]
      rcases rule with older|strong
      · left
        intro a low high
        exact older ⟨a,by omega⟩ low high
      exact Or.inr strong)
    (fun i active hi=>by
      rw [sizeU,sizeV,kEq] at *
      exact majority ⟨i,hi⟩ active)
  exact avoid (by simpa only [sizeU,kEq] using found)

theorem engine : TeamC48CutCheck.SplitEngine := by
  intro n G A S B once separate d h capB plans degree checked right absent
  apply bound G A S B once separate degree checked right
  simpa only [Nat.add_sub_of_le (by have := checked.2.1;omega : A.length≤48)] using absent

#print axioms engine
end Erdos556External.TeamC48SplitPaid
