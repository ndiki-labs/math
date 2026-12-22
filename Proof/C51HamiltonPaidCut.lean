module
import all EvenSeparatorDeficit
import all C51RankedDeficitCycles
import all EvenSeparatorUniform
import all Erdos556External.SelectedDegreeBudget

/-! A paid cut may split its budget using the known Hamilton closure
test in addition to the two historical insertion tests. -/
namespace Erdos556External.C51HamiltonPaidCut

open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion
open scoped Classical BigOperators
set_option autoImplicit false

def residualCheck (q r t j left : Nat) : Bool :=
  decide (j+4≤q ∧ 2*(left/(t-r+1))+r≤q)

def Hamilton (q δ j : Nat) : Prop :=
  q+1≤2*δ ∨ (1≤δ ∧ ∀ a,δ≤a → 2*a≤q → 2*j<(q-1-a)*a)

def hamiltonCheck (q δ j : Nat) : Bool :=
  decide (q+1≤2*δ) || (decide (1≤δ) &&
    (List.range (q/2+1-δ)).all fun i => decide (2*j<(q-1-(δ+i))*(δ+i)))

private theorem hamilton_sound {q δ j : Nat}
    (test : hamiltonCheck q δ j=true) : Hamilton q δ j := by
  rcases Bool.or_eq_true_iff.mp test with dirac | enough
  · exact Or.inl (of_decide_eq_true dirac)
  obtain ⟨positive,range⟩ := Bool.and_eq_true_iff.mp enough
  refine Or.inr ⟨of_decide_eq_true positive,?_⟩
  intro a lo hi
  have entry := List.all_eq_true.mp range (a-δ) (List.mem_range.mpr (by omega))
  rw [show δ+(a-δ)=a by omega] at entry
  exact of_decide_eq_true entry

def rankCheck (q r t delta j left : Nat) : Bool :=
  let inner := max delta (q-1-j)
  hamiltonCheck q inner j && decide (left<(t-r+1)*inner) &&
    (List.range r).all (fun i => decide (1 ≤ i → 2*(left/(t-r+i+1))+i<q))

def check (q r t delta budget : Nat) : Bool :=
  decide (3≤q ∧ 1≤r ∧ r≤t) &&
    (List.range (budget+1)).all fun j =>
      residualCheck q r t j (budget-j) || rankCheck q r t delta j (budget-j)

theorem sound {q r t delta budget : Nat} (checked : check q r t delta budget=true) :
    (3≤q ∧ 1≤r ∧ r≤t) ∧
      ∀ j,j≤budget →
        (j+4≤q ∧ 2*((budget-j)/(t-r+1))+r≤q) ∨
        (Hamilton q (max delta (q-1-j)) j ∧ budget-j<(t-r+1)*max delta (q-1-j) ∧
          ∀ i : Nat, 1 ≤ i → i < r → 2*((budget-j)/(t-r+i+1))+i<q) := by
  obtain ⟨stock,rows⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨of_decide_eq_true stock,?_⟩
  intro j within
  have row := List.all_eq_true.mp rows j (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp row with uniform | ordered
  · exact Or.inl (of_decide_eq_true uniform)
  have ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ordered
  have ⟨base,initial⟩ := Bool.and_eq_true_iff.mp first
  refine Or.inr ⟨hamilton_sound base,of_decide_eq_true initial,?_⟩
  intro i active fits
  exact of_decide_eq_true (List.all_eq_true.mp tail i (List.mem_range.mpr fits)) active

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
    {d r budget capB : Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (verified : check A.length r S.length (d-S.length) budget=true)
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
  obtain ⟨⟨size,positive,stock⟩,rows⟩ := sound verified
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
  rcases rows j jBudget with ⟨missing,uniform⟩ | ⟨base,initial,remaining⟩
  · have found := EvenSeparatorUniform.by_deficit (r := r) G U V size' sep room
      (by rwa [sizeU]) cross (by simpa only [sizeU,sizeV] using uniform)
    exact avoid (by simpa only [sizeU] using found)
  · let k := r-1
    have kEq : k+1=r := by dsimp [k];omega
    have localMinimum (x : Fin n) (hx : x∈U) :
        max (d-S.length) (A.length-1-j)≤G.degreeIn U.toList x := by
      have improved := vertex_missing G U x hx
      rw [sizeU] at improved
      exact Nat.max_le.mpr ⟨internal x hx,improved⟩
    have found := C51RankedDeficitCycles.by_rank (k := k) G U V size' sep
      (by rwa [kEq]) localMinimum (by simpa only [Hamilton,sizeU,j] using base) cross
      (by simpa only [sizeV,kEq] using initial)
      (by simpa only [sizeU,sizeV,kEq] using remaining)
    exact avoid (by simpa only [sizeU,kEq] using found)

#print axioms bound
end Erdos556External.C51HamiltonPaidCut
