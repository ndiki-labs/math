module
import all C8BipartiteBudget

/-! Christian Hissibini, private. Discharge the bipartite branch of the
C8 core reduction at each relevant actual order. -/
namespace Erdos556External.C8BipartiteClosure
open Erdos556 RamseyC9 ExteriorBlockReduction C8BipartiteNumbers C8BipartiteTriples
open scoped Classical BigOperators
set_option autoImplicit false

def Bipartite {n : Nat} (G : Graph n) : Prop :=
  ∃ part : Fin n → Bool, ∀ x y,G.Adj x y → part x≠part y

theorem bipartite_contains {n : Nat} (G : Graph n) (lower : 21≤n) (upper : n≤29)
    (floor : ∀ x,5≤G.degreeIn (List.finRange n) x) (density : 4*n+20≤G.edgeCount)
    (bipartite : Bipartite G) : ContainsExact G 8 := by
  classical
  obtain ⟨part,compatible⟩ := bipartite
  let L := (Finset.univ : Finset (Fin n)).filter (fun x=>part x=false)
  let R := (Finset.univ : Finset (Fin n)).filter (fun x=>part x=true)
  have apart : Disjoint L R := Finset.disjoint_left.mpr (fun _ left right=>
    Bool.false_ne_true ((Finset.mem_filter.mp left).2.symm.trans (Finset.mem_filter.mp right).2))
  have cover : L∪R=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    cases h : part x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have cover' : R∪L=Finset.univ := (Finset.union_comm _ _).trans cover
  have size : L.card+R.card=n := by
    rw [←Finset.card_union_of_disjoint apart,cover,Finset.card_univ,Fintype.card_fin]
  have left (x : Fin n) (hx : x∈L) (y : Fin n) (hy : y∈L) (e : G.Adj x y) : False :=
    compatible x y e ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have right (x : Fin n) (hx : x∈R) (y : Fin n) (hy : y∈R) (e : G.Adj x y) : False :=
    compatible x y e ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have rows := edge_payment G L R apart cover left right
  have swap := edge_payment G R L apart.symm cover' right left
  have cap : G.edgeCount≤L.card*R.card := by
    rw [rows,Nat.mul_comm L.card R.card]
    have per (y : Fin n) (_ : y∈R) : (neighbors G L y).card≤L.card :=
      Finset.card_le_card (fun _ hit=>(Finset.mem_filter.mp hit).1)
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s:=R) (g:=fun _=>L.card) per
  have rawDensity : target L.card R.card≤G.edgeCount := by simpa only [target,size] using density
  have swapDensity : target R.card L.card≤G.edgeCount := by simpa only [target,Nat.add_comm R.card L.card] using rawDensity
  have possible : feasible L.card R.card := ⟨by omega,by omega,rawDensity.trans cap⟩
  have possible' : feasible R.card L.card := ⟨by omega,by omega,swapDensity.trans (by rwa [Nat.mul_comm])⟩
  rcases wants_some_triple possible with need|need
  · obtain ⟨T,inT,three,wide⟩ := exists_common G L R upper rows rawDensity possible need
    exact C8BipartiteBudget.contains G R L T apart.symm cover' right left floor
      possible' swapDensity inT three wide
  obtain ⟨T,inT,three,wide⟩ := exists_common G R L upper swap swapDensity possible' need
  exact C8BipartiteBudget.contains G L R T apart cover left right floor
    possible rawDensity inT three wide

def NonbipartiteCoreGoal : Prop :=
  ∀ (n : Nat) (G : Graph n),21≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ¬Bipartite G → ContainsExact G 8

theorem ramsey_of_nonbipartite (remaining : NonbipartiteCoreGoal) : RamseyProperty 8 29 := by
  apply C8ConnectedReduction.ramsey_of_connected
  intro n G lower upper connected floor density
  by_cases bip : Bipartite G
  · exact bipartite_contains G lower upper floor density bip
  exact remaining n G lower upper connected floor density bip

#print axioms bipartite_contains
#print axioms ramsey_of_nonbipartite
end Erdos556External.C8BipartiteClosure
