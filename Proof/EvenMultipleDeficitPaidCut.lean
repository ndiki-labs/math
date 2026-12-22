module
import all EvenMultipleDeficitAnchors
import all EvenSeparatorDeficit

/-! Private Erdős #556 collaboration under Christian Hissibini.
Translate the traced multi-anchor insertion into an actual paid cut. -/
namespace Erdos556External.EvenMultipleDeficitPaidCut

open RamseyC9 Finset Even47Numerics EvenSeparatorInsertion
open scoped BigOperators
set_option autoImplicit false

private theorem side_minimum {n : Nat} (G : Graph n) (A S B : List (Fin n)) {d : Nat}
    (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x) :
    ∀ x∈A,d-S.length≤G.degreeIn A x := by
  classical
  intro x hx
  have low := degree x hx
  have zero := CutEdgeBudget.degree_zero G B x (noCross x hx)
  rw [G.degreeIn_append,G.degreeIn_append,zero,Nat.add_zero] at low
  have bound : G.degreeIn S x≤S.length := List.countP_le_length
  omega

private theorem finite_side {n : Nat} (A S : List (Fin n)) (once : (A++S).Nodup) :
    A.toFinset.card=A.length ∧ S.toFinset.card=S.length ∧ Disjoint A.toFinset S.toFinset := by
  classical
  obtain ⟨one,two,apart⟩ := List.nodup_append.mp once
  refine ⟨List.toFinset_card_of_nodup one,List.toFinset_card_of_nodup two,disjoint_left.mpr ?_⟩
  intro x hx hy
  exact apart x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl

theorem by_rank {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d k p budget capB : Nat}
    (degree : ∀ x∈A,d≤G.degreeIn (A++S++B) x)
    (space : k+1≤S.length) (pop : 1≤p) (enough : p≤k+1)
    (big : 4*(p-1)+3≤A.length) (positive : 4*(p-1)<d-S.length)
    (anchor : ∀ i,i<p → ∀ m,m≤A.length → budget <
      (S.length-(k+1)+i+1)*m+Nat.choose (A.length-m-(4*i-2)) 2)
    (connector : ∀ i : Nat, 1 ≤ i → i<p → budget <
      (d-S.length-(4*i-2)-1)*(d-S.length-(4*i-2)-1))
    (close : ∀ h,h≤4*(p-1) → ∀ a,d-S.length-h≤a → 2*a≤A.length-h →
      2*budget<(A.length-h-1-a)*a)
    (remaining : ∀ j,p≤j → j<k+1 →
      2*(budget/(S.length-(k+1)+j+1))+j<A.length)
    (right : G.edgeCountIn (S++B)≤capB)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G (A.length+(k+1))) :
    G.edgeCountIn (A++S++B)≤capB+pairs (A++S).length-pairs S.length-(budget+1) := by
  classical
  have onceSides := (List.nodup_append.mp once).1
  obtain ⟨sizeA,sizeS,sep⟩ := finite_side A S onceSides
  have onceA := (List.nodup_append.mp onceSides).1
  have order : (A.toFinset.toList).Perm A := by
    apply (List.perm_ext_iff_of_nodup A.toFinset.nodup_toList onceA).mpr
    intro x
    simp
  have internal (x : Fin n) (hx : x∈A.toFinset) : d-S.length≤G.degreeIn A.toFinset.toList x := by
    have agree : G.degreeIn A.toFinset.toList x=G.degreeIn A x := order.countP_eq _
    rw [agree]
    exact side_minimum G A S B noCross degree x (List.mem_toFinset.mp hx)
  apply EvenSeparatorDeficit.bound G A S B once noCross right
  by_contra! few
  unfold EvenSeparatorDeficit.deficit at few
  have bill : (EdgeDeficitBudget.missing G).edgeCountIn A.toFinset.toList+
      ∑ x∈S.toFinset,(missed G A.toFinset x).card≤budget := by
    rw [(EdgeDeficitBudget.missing G).edgeCountIn_perm order]
    exact few
  have found := EvenMultipleDeficitAnchors.by_rank (k:=k) (p:=p) G A.toFinset S.toFinset
    sep (by rwa [sizeS]) pop enough (by rwa [sizeA]) positive internal bill
    (by simpa only [sizeA,sizeS] using anchor) connector (by simpa only [sizeA] using close)
    (by simpa only [sizeA,sizeS] using remaining)
  exact avoid (sizeA ▸ found)

#print axioms by_rank

end Erdos556External.EvenMultipleDeficitPaidCut
