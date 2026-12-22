module
public meta import Lean.PrivateName
import all C13HeavyMixedBudget
import all C13ShortRimCutCoupling

/-! Christian Hissibini, private. The order-47 reduction uses a column
bound from the actual pentagon prefix to each later shortest odd rim.
A heavy cut at a heptagon lowers every other pentagon cut at that rim. -/
namespace Erdos556External.C13Order47MixedLedger

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain C13TerminalCutNumbers
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open C13PentagonPartitionBudget (image)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "order47Suffix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HeavyMixedBudget name.getId))

def column (p k : Nat) : Nat :=
  if k=7 then min (2*k*p) (max (10*p) (9*p+5)) else 2*k*p

def packing (p : Nat) (tail : List Nat) : Nat :=
  C13HeavyPentagonBudget.heavyPack p+tail.sum+crossCycles tail+(tail.map (column p)).sum

private theorem sum_stalk {n p : Nat} (G : Graph n) (P : Fin p→Rim G 5)
    (R : Rim G 7) (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (outside : ∀ i, Disjoint (Set.range (P i).vertices) (Set.range R.vertices)) :
    (∑ i, C13RimCutContacts.count R (P i))≤max (10*p) (9*p+5) := by
  classical
  let cuts (i : Fin p) := C13RimCutContacts.count R (P i)
  have small (i : Fin p) : cuts i≤14 := by
    unfold cuts
    rw [C13RimCutContacts.symmetric]
    exact C13MixedCutOptions.cap G (P i) R short (outside i)
  have tri : ¬G.ContainsCycle 3 := short 3 (by decide) (by decide)
  by_cases existsHigh : ∃ i, 11≤cuts i
  · obtain ⟨i,strong⟩ := existsHigh
    have erased (j : Fin p) (hj : j∈Finset.univ.erase i) : cuts j≤9 := by
      have ne := (Finset.mem_erase.mp hj).1
      by_contra! intermediate
      obtain ⟨A,_,hA⟩ := C13ShortRimCutCoupling.seven_five G R (P i) tri
      obtain ⟨B,hB,_⟩ := C13ShortRimCutCoupling.seven_five G R (P j) tri
      exact avoid (C13ShortRimCutCoupling.seven G R A B (Or.inr rfl) (Or.inr rfl)
        (hA strong) (hB intermediate) (outside i).symm (outside j).symm (separate ne.symm))
    have total := Finset.sum_le_sum (fun j hj => erased j hj)
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin] at total
    have paid := Finset.sum_erase_add Finset.univ cuts (Finset.mem_univ i)
    have iFit := i.isLt
    have boundI := small i
    have out : (∑ j,cuts j)≤9*p+5 := by omega
    exact out.trans (Nat.le_max_right _ _)
  have row (i : Fin p) : cuts i≤10 := by
    by_contra! many
    exact existsHigh ⟨i,many⟩
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at total
  exact total.trans (Nat.mul_comm p 10 ▸ Nat.le_max_left (10*p) (9*p+5))

private theorem any_column {n p k : Nat} (G : Graph n) (P : Fin p→Rim G 5)
    (R : Rim G k) (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (outside : ∀ i, Disjoint (Set.range (P i).vertices) (Set.range R.vertices)) :
    (∑ i, directed G (image (P i).vertices) (image R.vertices))≤column p k := by
  classical
  have reflect (i : Fin p) : directed G (image (P i).vertices) (image R.vertices) =
      C13RimCutContacts.count R (P i) :=
    (C13RimCutContacts.cut (P i) R).trans (C13RimCutContacts.symmetric (P i) R)
  simp_rw [reflect]
  have once (i : Fin p) : C13RimCutContacts.count R (P i) ≤ 2*k := by
    unfold C13RimCutContacts.count
    have rows := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun j _ =>
      at_most_two_contacts G (P i) (by decide) (by decide) short (R.vertices j)
        (fun a eq => Set.disjoint_left.mp (outside i) ⟨a,eq⟩ ⟨j,rfl⟩))
    simpa [Nat.mul_comm] using rows
  have coarse := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => once i)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    Nat.mul_comm p (2*k)] at coarse
  by_cases seven : k=7
  · subst k
    simp only [column,ite_eq_left rfl]
    exact le_min coarse (sum_stalk G P R short avoid separate outside)
  simpa only [column,ite_eq_right seven] using coarse

private theorem split_image {n u k : Nat} {G : Graph u} {R : Rim G k}
    (A : Fin u ↪ Fin n) (E : Exterior G R) :
    let rim := R.vertices.trans A
    let next := E.label.trans A
    Disjoint (image rim) (image next) ∧ image rim ∪ image next=image A := by
  classical
  intro rim next
  have apart : Disjoint (image rim) (image next) := by
    apply Finset.disjoint_left.mpr
    intro v hR hE
    obtain ⟨i,_,ri⟩ := Finset.mem_map.mp hR
    obtain ⟨j,_,ej⟩ := Finset.mem_map.mp hE
    exact E.fresh j i (A.injective (ri.trans ej.symm))
  refine ⟨apart,?_⟩
  ext v
  constructor
  · intro hv
    rcases Finset.mem_union.mp hv with hr|he
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hr
      exact Finset.mem_map.mpr ⟨R.vertices i,Finset.mem_univ _,eq⟩
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp he
    exact Finset.mem_map.mpr ⟨E.label j,Finset.mem_univ _,eq⟩
  intro hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
  by_cases onR : ∃ j, R.vertices j=i
  · obtain ⟨j,eq⟩ := onR
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,congrArg A eq⟩)
  obtain ⟨j,eq⟩ := E.exhaustive i (fun j eq => onR ⟨j,eq⟩)
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,congrArg A eq⟩)

private theorem sum_directed_union {n : Nat} (G : Graph n) (S T U : Finset (Fin n))
    (apart : Disjoint T U) : directed G S (T∪U)=directed G S T+directed G S U := by
  classical
  unfold directed
  simp only [Finset.sum_union apart,Finset.sum_add_distrib]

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
    obtain ⟨apart,all⟩ := split_image A E
    have cols := any_column G P W short avoid separate pW
    have tail := ih B rfl pB
    change image W.vertices ∪ image B=image A at all
    change Disjoint (image W.vertices) (image B) at apart
    rw [←all]
    simp_rw [sum_directed_union G _ _ _ apart,Finset.sum_add_distrib]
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
end Erdos556External.C13Order47MixedLedger
