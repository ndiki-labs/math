module
public meta import Lean.PrivateName
import all C7BondyErdosShortening
import all C13SixDenseCutPaths

/-! Prescribed routes used in the even-cycle case of Bondy–Erdős,
Theorem 2, restricted to the actual shores of a two-coloured rim. -/
namespace Erdos556External.C7TwoColourShoreRoutes

open C7BondyErdosShortening C13PathsOnDisjointSets
open C12ShortCircumference (relation)
open C13CliqueTenRowLedger (row)
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def graph {n : Nat} (c : Fin n→Fin n→Bool) (symm : Symmetric c) (shade : Bool) :
    RamseyC12.Graph n where
  adj x y := if x=y then false else c x y == shade
  symm x y := by
    by_cases e : x=y
    · subst y
      rfl
    rw [ite_eq_right e,ite_eq_right (fun h => e h.symm),symm x y]
  loopless x := ite_eq_left rfl

theorem adjacent {n : Nat} {c : Fin n→Fin n→Bool} {symm : Symmetric c} {shade : Bool}
    {x y : Fin n} :
    (graph c symm shade).adj x y=true ↔ x≠y ∧ c x y=shade := by
  by_cases e : x=y <;> simp [graph,e]

def IsClique {n : Nat} (c : Fin n→Fin n→Bool) (shade : Bool) (A : Finset (Fin n)) : Prop :=
  ∀ x∈A,∀ y∈A,x≠y → c x y=shade

macro "shoreEndpoints%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixDenseCutPaths
    `Erdos556External.C13SixDenseCutPaths.endpoints))

private theorem clique_path {n r : Nat} {c : Fin n→Fin n→Bool}
    (symm : Symmetric c) {shade : Bool} {A : Finset (Fin n)} (clique : IsClique c shade A)
    (positive : 0<r) (enough : r+1≤A.card) {x y : Fin n} (hx : x∈A) (hy : y∈A)
    (ne : x≠y) : Nonempty (On (relation (graph c symm shade)) r x y (↑A : Set (Fin n))) := by
  obtain ⟨v,first,last,member⟩ := (shoreEndpoints%) A positive enough hx hy ne
  refine ⟨⟨⟨v,v.injective,first,last,?_⟩,member⟩⟩
  intro i
  apply adjacent.mpr
  have diff : i.castSucc≠i.succ := by
    intro eq
    have same := congrArg Fin.val eq
    simp at same
  exact ⟨fun h=>diff (v.injective h),clique _ (member _) _ (member _) (fun h=>diff (v.injective h))⟩

theorem from_two_crossings {n r : Nat} {c : Fin n→Fin n→Bool}
    (symm : Symmetric c) {shade : Bool} {A B : Finset (Fin n)}
    (apart : Disjoint A B) (aClique : IsClique c shade A) (bClique : IsClique c shade B)
    (lower : 4≤r) (roomA : r≤A.card) (roomB : r≤B.card)
    {x x' y y' : Fin n} (xA : x∈A) (x'A : x'∈A) (yB : y∈B) (y'B : y'∈B)
    (diffA : x≠x') (diffB : y≠y') (xy : c x y=shade) (x'y' : c x' y'=shade) :
    Mono c (2*r-1) shade := by
  obtain ⟨P⟩ := clique_path symm aClique (r:=r-1) (by omega) (by omega) xA x'A diffA
  obtain ⟨Q⟩ := clique_path symm bClique (r:=r-2) (by omega) (by omega) y'B yB diffB.symm
  have disj : Disjoint (↑A : Set (Fin n)) ↑B := by
    simpa only [Finset.disjoint_coe] using apart
  have bridge : (relation (graph c symm shade)).Adj x' y' :=
    adjacent.mpr ⟨fun e=>Finset.disjoint_left.mp apart x'A (e.symm ▸ y'B),x'y'⟩
  let S := connect P Q disj bridge
  have terminal : (relation (graph c symm shade)).Adj y x :=
    adjacent.mpr ⟨fun e=>Finset.disjoint_left.mp apart xA (e.symm ▸ yB),(symm y x).trans xy⟩
  have closed := (relation (graph c symm shade)).cycle_embedding_of_closed_path S.path terminal
  have count : (r-1+1+(r-2))+1=2*r-1 := by omega
  rw [←count]
  exact ⟨S.path.vertex,S.path.injective,fun i=>(adjacent.mp (closed i)).2⟩

theorem from_star {n : Nat} {c : Fin n→Fin n→Bool}
    (symm : Symmetric c) {shade : Bool} {A B : Finset (Fin n)} {hub : Fin n}
    (apart : Disjoint A B) (roomA : 4≤A.card) (roomB : 4≤B.card)
    (regular : ∀ x∈A,∀ y∈B,x≠hub→c x y=shade)
    (hubDegree : 2≤(row (graph c symm shade) B hub).card)
    {a b w : Fin n} (aA : a∈A) (bB : b∈B) (outside : w∉A∪B)
    (wa : c w a=shade) (wb : c w b=shade) : Mono c 7 shade := by
  let H := graph c symm shade
  have neighbors (x : Fin n) (hx : x∈B) (y : Fin n) (hy : y∈B) (_ : x≠y) :
      3≤(row H A x∩row H A y).card := by
    refine (show 3≤(A.erase hub).card from (Finset.pred_card_le_card_erase.trans' (by omega))).trans
      (Finset.card_le_card ?_)
    intro a ha
    obtain ⟨fresh,inA⟩ := Finset.mem_erase.mp ha
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨inA,adjacent.mpr ?_⟩,
      Finset.mem_filter.mpr ⟨inA,adjacent.mpr ?_⟩⟩
    · exact ⟨fun e=>Finset.disjoint_left.mp apart inA (e ▸ hx),(symm x a).trans (regular a inA x hx fresh)⟩
    · exact ⟨fun e=>Finset.disjoint_left.mp apart inA (e ▸ hy),(symm y a).trans (regular a inA y hy fresh)⟩
  have degree : 2≤(row H B a).card := by
    by_cases e : a=hub
    · simpa [e,H] using hubDegree
    have covered : row H B a=B := by
      ext y
      simp only [row,Finset.mem_filter]
      exact ⟨And.left,fun hy=>⟨hy,adjacent.mpr
        ⟨fun eq=>Finset.disjoint_left.mp apart aA (eq.symm ▸ hy),regular a aA y hy e⟩⟩⟩
    rw [covered]
    omega
  obtain ⟨P⟩ := C13SixDenseCutPaths.odd_path (r:=2) H B A apart.symm
    (by decide) (by omega) neighbors bB aA degree
  have fresh : ∀ i,P.path.vertex i≠w := by
    intro i eq
    apply outside
    rw [Finset.union_comm]
    exact eq ▸ P.contained i
  have edgeA : (relation H).Adj a w :=
    adjacent.mpr ⟨fun eq=>outside (Finset.mem_union_left B (eq ▸ aA)),(symm a w).trans wa⟩
  have edgeB : (relation H).Adj w b :=
    adjacent.mpr ⟨fun eq=>outside (Finset.mem_union_right A (eq.symm ▸ bB)),wb⟩
  let Q := P.path.snoc w fresh edgeA
  have closed := (relation H).cycle_embedding_of_closed_path Q edgeB
  exact ⟨Q.vertex,Q.injective,fun i=>(adjacent.mp (closed i)).2⟩

#print axioms from_two_crossings
#print axioms from_star
end Erdos556External.C7TwoColourShoreRoutes
