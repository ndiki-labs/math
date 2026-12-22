module
public meta import Lean.PrivateName
import all C13Order47MixedLedger
import all C13Order49PentagonLongerCuts

/-! Extend the cut ledger of the real peeling chain with the caps for
pentagon contacts with nine- and eleven-rims. -/
namespace Erdos556External.C13Order49MixedLedger

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain C13TerminalCutNumbers
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open C13PentagonPartitionBudget (image)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "priorMixedLedger%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order47MixedLedger name.getId))

def column (p k : Nat) : Nat :=
  if k=9 then 12*p else if k=11 then 11*p else C13Order47MixedLedger.column p k

def packing (p : Nat) (tail : List Nat) : Nat :=
  C13HeavyPentagonBudget.heavyPack p+tail.sum+crossCycles tail+(tail.map (column p)).sum

private theorem any_column {n p k : Nat} (G : Graph n) (P : Fin p→Rim G 5)
    (R : Rim G k) (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (outside : ∀ i, Disjoint (Set.range (P i).vertices) (Set.range R.vertices)) :
    (∑ i, directed G (image (P i).vertices) (image R.vertices))≤column p k := by
  classical
  have pay (rate : Nat) (each : ∀ i,C13RimCutContacts.count (P i) R≤rate) :
      (∑ i, directed G (image (P i).vertices) (image R.vertices))≤rate*p := by
    have ledger (i : Fin p) : directed G (image (P i).vertices) (image R.vertices) =
        C13RimCutContacts.count (P i) R := C13RimCutContacts.cut (P i) R
    simp_rw [ledger]
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at sum
  by_cases nine : k=9
  · subst k
    exact pay 12 (fun i=>C13Order49PentagonLongerCuts.nine G (P i) R (outside i) short avoid)
  by_cases eleven : k=11
  · subst k
    exact pay 11 (fun i=>C13Order49PentagonLongerCuts.eleven G (P i) R (outside i) short avoid)
  simpa only [column,ite_eq_right nine,ite_eq_right eleven] using
    (priorMixedLedger% Erdos556External.C13Order47MixedLedger.any_column) G P R short avoid separate outside

private theorem suffix_columns {u m : Nat} {K : Graph u} {L : Fin m ↪ Fin u} {lengths : List Nat}
    (chain : Chain K m L lengths) {n p : Nat} (G : Graph n) (P : Fin p→Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) :
    ∀ A : Fin u ↪ Fin n, K=G.induced A A.injective →
      (∀ i, Disjoint (Set.range (P i).vertices) (Set.range A)) →
      (∑ i, directed G (image (P i).vertices) (image A))≤
        (∑ i, directed G (image (P i).vertices) (image (L.trans A)))+
          (lengths.map (column p)).sum := by
  induction chain with
  | stop =>
    intro A _ _
    simp [Function.Embedding.refl_trans]
  | @cut u k m K R E next lengths odd large shorter edges rest ih =>
    intro A eq clear
    subst K
    let W := C13ShortRimCutCoupling.transportRim G A R
    let B := E.label.trans A
    have pW (i : Fin p) : Disjoint (Set.range (P i).vertices) (Set.range W.vertices) :=
      (clear i).mono_right (by rintro _ ⟨j,rfl⟩; exact ⟨R.vertices j,rfl⟩)
    have pB (i : Fin p) : Disjoint (Set.range (P i).vertices) (Set.range B) :=
      (clear i).mono_right (by rintro _ ⟨j,rfl⟩; exact ⟨E.label j,rfl⟩)
    obtain ⟨apart,all⟩ := (priorMixedLedger% Erdos556External.C13Order47MixedLedger.split_image) A E
    have cols := any_column G P W short avoid separate pW
    have tail := ih B rfl pB
    change image W.vertices ∪ image B=image A at all
    change Disjoint (image W.vertices) (image B) at apart
    rw [←all]
    simp_rw [(priorMixedLedger% Erdos556External.C13Order47MixedLedger.sum_directed_union) G _ _ _ apart,Finset.sum_add_distrib]
    have eqEmbedding : (next.trans E.label).trans A=next.trans B := by
      ext x
      rfl
    rw [eqEmbedding]
    simp only [List.map_cons,List.sum_cons]
    change _ ≤ (∑ i,directed G (image (P i).vertices) (image (next.trans B)))+
      (column p k+(lengths.map (column p)).sum)
    omega

theorem account {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (prefixRate suffixRate : Nat)
    (prefixBound : ∀ r : Rim G 5, Disjoint (Set.range r.vertices) (Set.range L) →
      directed G (image r.vertices) (image L)≤prefixRate)
    (suffixBound : ∀ {u : Nat} (A : Fin u ↪ Fin n) (B : Fin m ↪ Fin u),
      B.trans A=L → Chain (G.induced A A.injective) m B tail →
      (G.induced A A.injective).edgeCount≤(G.induced L L.injective).edgeCount+
        tail.sum+crossCycles tail+tail.length*suffixRate) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+p*prefixRate+tail.length*suffixRate := by
  classical
  obtain ⟨u,A,B,front,back,same⟩ := C13ChainPrefix.split chain _ _ rfl
  obtain ⟨P,disjoint,clean,cover⟩ := C13PentagonPartitionBudget.realize front
  have whole := C13HeavyPentagonBudget.account G P A short avoid disjoint clean cover
  have contacts := suffix_columns back G P short avoid disjoint A rfl clean
  rw [same] at contacts
  have ready (i : Fin p) : directed G (image (P i).vertices) (image L)≤prefixRate := by
    apply prefixBound
    apply (clean i).mono_right
    rintro _ ⟨x,rfl⟩
    exact ⟨B x,DFunLike.congr_fun same x⟩
  have charge := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ready i)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at charge
  have below := suffixBound A B same back
  unfold packing C13HeavyPentagonBudget.heavyPack
  omega

theorem coarse {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+(p+tail.length)*(2*m) := by
  have h := account G L tail chain short avoid (2*m) (2*m)
    (fun r clean=>C13PentagonTerminalContacts.coarse G r L short clean)
    ((order47Suffix% Erdos556External.C13HeavyMixedBudget.plain_suffix) G L tail)
  rw [Nat.add_mul]
  omega

theorem same_shores {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail)) (small : ∀ k∈tail,k≤11)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uRoutes : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) U)
    (vRoutes : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) V) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+
      (p+tail.length)*C13WideSuffixBudget.reducedCut m U.card V.card := by
  let rate := C13WideSuffixBudget.reducedCut m U.card V.card
  have h := account G L tail chain short avoid rate rate
    (fun r clean=>C13PurePentagonBudget.cut G r L short avoid clean U V apart
      (fun x hx y hy diff=>uRoutes x hx y hy diff 8 (by decide) (by decide) (by decide))
      (fun x hx y hy diff=>vRoutes x hx y hy diff 8 (by decide) (by decide) (by decide))) (by
    intro u A B same actual
    let F := G.induced A A.injective
    have avoids : ¬F.ContainsCycle 13 := by
      rintro ⟨f,inj,edges⟩
      exact avoid ⟨A ∘ f,A.injective.comp inj,edges⟩
    have pull (S : Finset (Fin m)) (paths : C13ShortMarkedPaths.Routes (relation (G.induced L L.injective)) S) :
        C13ShortMarkedPaths.Routes (relation (F.induced B B.injective)) S := by
      change C13ShortMarkedPaths.Routes (relation (G.induced (B.trans A) (B.trans A).injective)) S
      rwa [same]
    have cap := C13WideSuffixBudget.account actual U V apart avoids small (pull U uRoutes) (pull V vRoutes)
    change F.edgeCount≤(G.induced (B.trans A) (B.trans A).injective).edgeCount+
      tail.sum+crossCycles tail+tail.length*rate at cap
    rwa [same] at cap)
  change _≤_+(p+tail.length)*rate
  rw [Nat.add_mul]
  omega

#print axioms coarse
#print axioms same_shores
end Erdos556External.C13Order49MixedLedger
