module
public meta import Lean.PrivateName
import all C13Order49NineCutModel

/-! Realize one of the finite cores as a subgraph of the two actual
pentagons, on exactly the same ten vertices. -/
namespace Erdos556External.C13Order49NineCutRecruit

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13PentagonAlignment (pair consecutive)
open C13Order49NineCutModel
open C13RimCutContacts (count)
open RamseyC9 (cycleStep)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rimTurn%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonStrongMotifs name.getId))
macro "chargeMotif%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49OneCutReduction name.getId))
macro "pairRows%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonAlignment name.getId))
macro "eightRows%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonEightContacts name.getId))

private theorem rotation {n : Nat} (G : Graph n) (P Q : Rim G 5)
    (short : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices)) (rich : 9≤count P Q) :
    ∃ x : Fin 5, (touches Q (P.vertices x)).Nonempty ∧
      ∀ i,i≠x→(touches Q (P.vertices i)).card=2 := by
  classical
  let row (i : Fin 5) := (touches Q (P.vertices i)).card
  have cap (i : Fin 5) : row i≤2 := at_most_two_contacts G Q (by decide) (by decide) short _
    (fun j eq=>Set.disjoint_left.mp apart ⟨i,rfl⟩ ⟨j,eq⟩)
  have paid (x : Fin 5) : row x+8≥9 := by
    have tally := Finset.sum_erase_add (s:=Finset.univ) row (Finset.mem_univ x)
    have other := Finset.sum_le_sum (s:=Finset.univ.erase x) (fun i _=>cap i)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ,Fintype.card_fin] at other
    change 9≤∑ i,row i at rich
    omega
  have nonzero (x : Fin 5) : (touches Q (P.vertices x)).Nonempty :=
    Finset.card_pos.mp (by change 0<row x;have h := paid x;omega)
  by_cases full : ∀ i,row i=2
  · exact ⟨0,nonzero 0,fun i _=>full i⟩
  push Not at full
  obtain ⟨x,xDeficient⟩ := full
  refine ⟨x,nonzero x,fun y ne=>?_⟩
  by_contra deficient
  let others := (Finset.univ.erase x).erase y
  have yMem : y∈Finset.univ.erase x := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  have split := Finset.sum_erase_add (s:=Finset.univ) row (Finset.mem_univ x)
  have split' := Finset.sum_erase_add (s:=Finset.univ.erase x) row yMem
  have fees := Finset.sum_le_sum (s:=others) (fun i _=>cap i)
  have size : others.card=3 := by
    simp only [others,Finset.card_erase_of_mem yMem,Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ,Fintype.card_fin]
  rw [Finset.sum_const,Nat.nsmul_eq_mul,size] at fees
  change (∑ i∈others,row i)+row y=_ at split'
  change row y≠2 at deficient
  change 9≤∑ i,row i at rich
  have yesX := cap x
  have yesY := cap y
  omega

structure Witness {n : Nat} {G : Graph n} (P Q : Rim G 5) where
  mode : Fin 3
  label : Fin 10 ↪ Fin n
  whole : Set.range label=Set.range P.vertices∪Set.range Q.vertices
  embed : ∀ {a b},(core mode).Adj a b→(relation G).Adj (label a) (label b)

theorem realize {n : Nat} (G : Graph n) (P Q : Rim G 5)
    (short : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices)) (rich : 9≤count P Q) :
    Nonempty (Witness P Q) := by
  classical
  obtain ⟨a,existsFirst,others⟩ := rotation G P Q short apart rich
  let R := (rimTurn% Erdos556External.C13PentagonStrongMotifs.turn) P a false
  have rRange := (rimTurn% Erdos556External.C13PentagonStrongMotifs.range_turn) P a false
  have rApart : Disjoint (Set.range R.vertices) (Set.range Q.vertices) := by
    change Disjoint (Set.range R.vertices) (Set.range Q.vertices)
    rw [show Set.range R.vertices=Set.range P.vertices from rRange]
    exact apart
  have start : R.vertices 0=P.vertices a := congrArg P.vertices
    ((rimTurn% Erdos556External.C13PentagonStrongMotifs.zero) a false)
  obtain ⟨s,hs⟩ := existsFirst
  have first : s∈touches Q (R.vertices 0) := by rwa [start]
  have rowSize (i : Fin 5) (ne : i≠0) : (touches Q (R.vertices i)).card=2 := by
    apply others
    intro eq
    apply ne
    apply ((rimTurn% Erdos556External.C13PentagonStrongMotifs.bijective) a false).1
    exact eq.trans ((rimTurn% Erdos556External.C13PentagonStrongMotifs.zero) a false).symm
  have rowPair (i : Fin 5) (ne : i≠0) : ∃ z,touches Q (R.vertices i)=pair z := by
    obtain ⟨z,h⟩ := (eightRows% Erdos556External.C13PentagonEightContacts.row_pair)
      G Q short (fun j eq=>Set.disjoint_left.mp rApart ⟨i,rfl⟩ ⟨j,eq⟩) (rowSize i ne)
    exact ⟨z,h.symm⟩
  obtain ⟨b,hb⟩ := rowPair 1 (by decide)
  obtain ⟨c,hc⟩ := rowPair 2 (by decide)
  obtain ⟨d,hd⟩ := rowPair 3 (by decide)
  obtain ⟨e,he⟩ := rowPair 4 (by decide)
  let noTriangles := short 3 (by decide) (by decide)
  have dis1 := C13RimCutContacts.separate G R Q noTriangles 1
  have dis2 := C13RimCutContacts.separate G R Q noTriangles 2
  have dis3 := C13RimCutContacts.separate G R Q noTriangles 3
  have dis0 := C13RimCutContacts.separate G R Q noTriangles 0
  have dis4 := C13RimCutContacts.separate G R Q noTriangles 4
  change Disjoint (touches Q (R.vertices 1)) (touches Q (R.vertices 2)) at dis1
  change Disjoint (touches Q (R.vertices 2)) (touches Q (R.vertices 3)) at dis2
  change Disjoint (touches Q (R.vertices 3)) (touches Q (R.vertices 4)) at dis3
  change Disjoint (touches Q (R.vertices 0)) (touches Q (R.vertices 1)) at dis0
  change Disjoint (touches Q (R.vertices 4)) (touches Q (R.vertices 0)) at dis4
  rw [hb,hc] at dis1
  rw [hc,hd] at dis2
  rw [hd,he] at dis3
  rw [hb] at dis0
  rw [he] at dis4
  have legal : Legal b c d e s := ⟨
    (pairRows% Erdos556External.C13PentagonAlignment.disjoint_pair) _ _ dis1,
    (pairRows% Erdos556External.C13PentagonAlignment.disjoint_pair) _ _ dis2,
    (pairRows% Erdos556External.C13PentagonAlignment.disjoint_pair) _ _ dis3,
    fun h=>Finset.disjoint_left.mp dis0 first h,fun h=>Finset.disjoint_left.mp dis4 h first⟩
  have sub (i : Fin 5) : support b c d e s i⊆touches Q (R.vertices i) := by
    fin_cases i <;> simp only [support]
    · intro j hj
      exact Finset.mem_singleton.mp hj ▸ first
    · simpa [hb] using (Finset.Subset.refl (pair b))
    · simpa [hc] using (Finset.Subset.refl (pair c))
    · simpa [hd] using (Finset.Subset.refl (pair d))
    simpa [he] using (Finset.Subset.refl (pair e))
  obtain ⟨mode,rev,shift,inv,uses⟩ := covered _ _ _ _ _ legal
  let L := (rimTurn% Erdos556External.C13PentagonStrongMotifs.turn) R 0 rev
  let K := (rimTurn% Erdos556External.C13PentagonStrongMotifs.turn) Q shift inv
  have sameL : Set.range L.vertices=Set.range P.vertices :=
    ((rimTurn% Erdos556External.C13PentagonStrongMotifs.range_turn) R 0 rev).trans rRange
  have sameK : Set.range K.vertices=Set.range Q.vertices :=
    (rimTurn% Erdos556External.C13PentagonStrongMotifs.range_turn) Q shift inv
  have separate : Disjoint (Set.range L.vertices) (Set.range K.vertices) := by rwa [sameL,sameK]
  let A := (chargeMotif% Erdos556External.C13Order49OneCutReduction.motif) L K separate
  have whole : Set.range A=Set.range P.vertices∪Set.range Q.vertices := by
    rw [show Set.range A=Set.range L.vertices∪Set.range K.vertices from
      (chargeMotif% Erdos556External.C13Order49OneCutReduction.image_motif) L K separate,sameL,sameK]
  have inside (W : Rim G 5) (i j : Fin 5) (e : consecutive i j=true) :
      (relation G).Adj (W.vertices i) (W.vertices j) :=
    (rimTurn% Erdos556External.C13PentagonStrongMotifs.onRim) W i j e
  have across (i j : Fin 5) (e : (core mode).Adj (Fin.castAdd 5 i) (Fin.natAdd 5 j)) :
      (relation G).Adj (L.vertices i) (K.vertices j) :=
    (relation G).symmetric ((touches_iff Q _ _).mp (sub _ (uses i j (between mode i j e))))
  refine ⟨⟨mode,A,whole,?_⟩⟩
  unfold A
  intro i j edge
  rcases (chargeMotif% Erdos556External.C13Order49OneCutReduction.addresses) i with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases (chargeMotif% Erdos556External.C13Order49OneCutReduction.addresses) j with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
    simp only [(chargeMotif% Erdos556External.C13Order49OneCutReduction.motif_left),
      (chargeMotif% Erdos556External.C13Order49OneCutReduction.motif_right)]
  · exact inside L x y (within_left mode x y edge)
  · exact across x y edge
  · exact (relation G).symmetric (across y x ((core mode).symmetric edge))
  exact inside K x y (within_right mode x y edge)

#print axioms realize
end Erdos556External.C13Order49NineCutRecruit
