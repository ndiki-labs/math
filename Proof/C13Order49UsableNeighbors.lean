module
public meta import Lean.PrivateName
import all C13Order49UsableEven

/-! The terminal two-pentagon block uses degree 12 on the shore of
size 19 and degree 11 on the shore of size 20. A good endpoint has
two usable neighbours, allowing the second attachment to stay fresh. -/
namespace Erdos556External.C13Order49UsableNeighbors

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open C13TerminalMarking (retained)
open scoped BigOperators
set_option autoImplicit false

macro "c13neighbors49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48ReadyNeighbors name.getId))

macro "c13degree49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

noncomputable def usableNeighbors {m : Nat} (H : Graph m) (part : Fin m→Bool)
    (c : Bool) (minimum : Nat) (x : Fin m) : Finset (Fin m) :=
  retained H part (!c) minimum ∩ neighbors H part c x

theorem count_above {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (D minimum k : Nat) (x : Fin m) (hx : x∈side part c)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤D)
    (threshold : minimum≤(side part c).card)
    (degree : k≤H.degreeIn (sideList part (!c)) x)
    (budget : D < (side part (!c)).card-H.degreeIn (sideList part (!c)) x+
      ((side part c).card-minimum+1)*(H.degreeIn (sideList part (!c)) x-k+1)) :
    k≤(usableNeighbors H part c minimum x).card := by
  let T := retained H part (!c) minimum
  let f := (side part c).card-minimum+1
  have low (y : Fin m) (hy : y∈neighbors H part c x) (unusable : y∉T) :
      f≤(defects H part (!c) y).card := by
    have on := (neighbors_spec.mp hy).1
    have below : H.degreeIn (sideList part c) y<minimum := by
      by_contra! ge
      exact unusable (Finset.mem_filter.mpr ⟨on,by simpa only [Bool.not_not] using ge⟩)
    have exactRows := (c13degree49% Erdos556External.C13BipartiteDefects.row_total) H part (!c) y
    rw [Bool.not_not] at exactRows
    dsimp only [f]
    omega
  have paid := (c13neighbors49% Erdos556External.C13Order48ReadyNeighbors.neighbors_after_filter)
    H part c x hx D bill T f low
  by_contra! small
  change (T∩neighbors H part c x).card<k at small
  have room : H.degreeIn (sideList part (!c)) x-k+1≤
      H.degreeIn (sideList part (!c)) x-(T∩neighbors H part c x).card := by omega
  have mul := Nat.mul_le_mul_left f room
  exact (Nat.not_lt_of_ge ((Nat.add_le_add_left mul _).trans paid)) budget

theorem pool_of_thirteen {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (a b D k : Nat) (left : (side part c).card=a) (right : (side part (!c)).card=b)
    (bill : (∑ v∈side part c,(defects H part c v).card)≤D)
    (positive : 13≤b) (budget : D/(b-12)+k≤a) :
    k≤(retained H part c 13).card := by
  let A := retained H part c 13
  let S := side part c
  let L := S\A
  have subset : A⊆S := Finset.filter_subset _ _
  have cost (x : Fin m) (hx : x∈L) : b-12≤(defects H part c x).card := by
    have h := Finset.mem_sdiff.mp hx
    have deg : H.degreeIn (sideList part (!c)) x<13 := by
      by_contra! enough
      exact h.2 (Finset.mem_filter.mpr ⟨h.1,enough⟩)
    have row := (c13degree49% Erdos556External.C13BipartiteDefects.row_total) H part c x
    rw [right] at row
    omega
  have paid := Finset.sum_le_sum (s:=L) cost
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at paid
  have fits := (paid.trans (Finset.sum_le_sum_of_subset (f:=fun v=>(defects H part c v).card)
    (Finset.sdiff_subset : L⊆S))).trans bill
  have above : L.card≤D/(b-12) := (Nat.le_div_iff_mul_le (by omega)).mpr fits
  have size := Finset.card_sdiff_of_subset subset
  change L.card=(side part c).card-A.card at size
  rw [left] at size
  change k≤A.card
  omega

theorem good_and_simple {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (minimum : Nat) (bound : (side part c).card≤20)
    (enough : (side part c).card≤minimum+9)
    (A : Finset (Fin m)) (stock : 5≤A.card) (onA : A⊆side part (!c))
    (degreeA : ∀ z∈A,13≤H.degreeIn (sideList part c) z)
    {x y : Fin m} (hx : x∈side part c) (hy : y∈side part c) (ne : x≠y)
    (simple : 1≤(usableNeighbors H part c minimum x).card)
    (good : 2≤(usableNeighbors H part c minimum y).card) :
    ∀ l,6≤l→l≤10→l%2=0→Nonempty (H.SimplePath l x y) := by
  classical
  let X := usableNeighbors H part c minimum x
  let Y := usableNeighbors H part c minimum y
  have positive : 0<X.card := Nat.zero_lt_one.trans_le simple
  obtain ⟨u,hu⟩ := Finset.card_pos.mp positive
  have room : 0<(Y.erase u).card := by
    by_cases present : u∈Y
    · rw [Finset.card_erase_of_mem present]
      change 2≤Y.card at good
      omega
    rw [Finset.erase_eq_of_notMem present]
    change 2≤Y.card at good
    omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp room
  obtain ⟨vu,hv⟩ := Finset.mem_erase.mp hv
  obtain ⟨hu,edgeU⟩ := Finset.mem_inter.mp hu
  obtain ⟨hv,edgeV⟩ := Finset.mem_inter.mp hv
  obtain ⟨uSide,uDegree⟩ := Finset.mem_filter.mp hu
  obtain ⟨vSide,vDegree⟩ := Finset.mem_filter.mp hv
  rw [Bool.not_not] at uDegree vDegree
  intro l low high parity
  let j := l/2-2
  have length : 2*(j+1)+2=l := by dsimp [j];omega
  rw [←length]
  exact C13Order49UsableEven.return_path H part c A stock onA degreeA bound hx hy
      uSide vSide ne vu.symm (neighbors_spec.mp edgeU).2 (H.symmetric (neighbors_spec.mp edgeV).2)
      (by omega) (by omega) j (by dsimp [j];omega) (by dsimp [j];omega)

#print axioms count_above
#print axioms pool_of_thirteen
#print axioms good_and_simple
end Erdos556External.C13Order49UsableNeighbors
