module
public meta import Lean.PrivateName
import all C13SixCutTwentyNine
import all C13SixRemainder225
import all C13SixThirtyFastArithmetic

/-! Christian Hissibini, private. Apply both deletion bounds to the actual
exterior of the six-clique return. -/
namespace Erdos556External.C13SixTwoDeletionBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13CliqueNineShortBudget C13SixMarkedReturnDebits C13SixChordCount C13SixChordRowLimits
open C13SixThirtyFastArithmetic
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13BipartiteDefects C13SixNearCutBudget
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "oldExteriorMem%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixNearCutBudget
    `Erdos556External.C13SixNearCutBudget.embeds_mem))

macro "oldExteriorEdges%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixNearCutBudget
    `Erdos556External.C13SixNearCutBudget.exactEdges))

macro "oldExteriorSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixNearCutBudget
    `Erdos556External.C13SixNearCutBudget.bipartition))

private theorem from_shores {n : Nat} (G : Graph n) (W A B : Finset (Fin n)) (cover : A∪B=W)
    (quietA : C13SixRemainder225.Quiet G A) (quietB : C13SixRemainder225.Quiet G B) :
    (relation (inducedExterior G W)).Bipartite := by
  classical
  let tag := exteriorEmbedding W
  refine ⟨fun i=>decide (tag i∈A),?_⟩
  intro i j edge equal
  change G.adj (tag i) (tag j)=true at edge
  have within (i : Fin W.card) : tag i∈A ∨ tag i∈B := by
    have h := (oldExteriorMem%) W i
    exact Finset.mem_union.mp (cover.symm ▸ h)
  by_cases iA : tag i∈A
  · have jA : tag j∈A := by simpa [iA] using equal.symm
    exact quietA _ iA _ jA edge
  have iB : tag i∈B := (within i).resolve_left iA
  have jB : tag j∈B := (within j).resolve_left (by
    intro jA
    simp [iA,jA] at equal)
  exact quietB _ iB _ jB edge

def TwoDeletionBounds {n : Nat} (G : Graph n) (W : Finset (Fin n)) : Prop :=
  NearCutBounds G W ∧
  (∀ S⊆W,S.card=29 → G.edgeCountIn S.toList≤197) ∧
  G.edgeCountIn W.toList≤224

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

theorem bounded (G : Graph n)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (len : M.length=11) (order : n=49) :
    let W := (cliqueSet f)ᶜ\pathSet M
    NearCutBounds G W → TwoDeletionBounds G W := by
  classical
  dsimp only
  intro previous
  have long := C13CliqueSixLongGeometry.length G f clique avoid M
  let K := cliqueSet f
  let R := Kᶜ
  let P := pathSet M
  let W := R\P
  let H := marked G f W
  let j := ends M
  have rOut (x : Fin n) (hx : x∈R) : x∉Set.range f := by simpa [R,K,in_clique] using hx
  have pR : P⊆R := by
    intro x hx
    apply Finset.mem_compl.mpr
    rintro inK
    obtain ⟨i,rfl⟩ := (in_path M x).mp hx
    exact M.route.exterior i ((in_clique f _).mp inK)
  have wR : W⊆R := Finset.sdiff_subset
  have out (x : Fin n) (hx : x∈W) : x∉Set.range f := rOut x (wR hx)
  have off (x : Fin n) (hx : x∈W) : x∉Set.range M.route.path.vertex :=
    fun touch=>(Finset.mem_sdiff.mp hx).2 ((in_path M x).mpr touch)
  have kSize : K.card=6 := by simp [K,cliqueSet]
  have rSize : R.card=n-6 := by simp [R,Finset.card_compl,kSize]
  have pSize : P.card=M.length+1 := by simp [P,pathSet]
  have apart : Disjoint P W := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : P∪W=R := Finset.union_sdiff_of_subset pR
  have wSize : P.card+W.card=R.card := by rw [←Finset.card_union_of_disjoint apart,cover]
  have floorW : W.card=31 := by omega
  have pEdges : G.edgeCountIn P.toList≤M.length+7 := C13CliqueSixLongRows.path_edges M long
  have endBudget := C13SixEndsDebit.paid M long avoid
    (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (rOut x (pR hx)))
  change (∑ x∈P,(attachments G f x).card)≤C13SixEndsDebit.cap M.length j at endBudget
  have attachW := (thirtyOneRowBill%) W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (thirtyOneSplit%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (thirtyOneSplit%) G P W apart
  rw [cover,symmetric G P W,directed_rows] at external
  change G.edgeCountIn R.toList=G.edgeCountIn P.toList+G.edgeCountIn W.toList+
    (∑ z∈W,(row G (pathSet M) z).card) at external
  simp_rw [C13CliqueSixOffRows.row_count M] at external
  have totalEdge : G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn P.toList+
      G.edgeCountIn W.toList+(∑ x∈W,(C13CliqueSixOffRows.slots M x).card)+
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by
    rw [external] at full
    simpa only [Nat.add_assoc] using full
  have fee : (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))=
      (∑ x∈W,(slots M x).card)+(W.filter (fun x=>0<(attachments G f x).card)).card := by
    simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have tally : G.edgeCount≤fixed 11 H.card j 5+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList := by
    rw [fee]
    change G.edgeCount≤15+11+7+C13SixEndsDebit.cap 11 j+4*H.card+
      ((∑ x∈W,(slots M x).card)+(W.filter (fun x=>0<(attachments G f x).card)).card)+G.edgeCountIn W.toList
    rw [len] at pEdges endBudget
    omega
  change NearCutBounds G W at previous
  have need : 392≤G.edgeCount := by
    have exactFloor : C13OddRimBudget.manuscriptFloor n=392 :=
      (congrArg C13OddRimBudget.manuscriptFloor order).trans (by decide +kernel)
    rwa [←exactFloor]
  have cap29 (S : Finset (Fin n)) (sub : S⊆W) (size : S.card=29) : G.edgeCountIn S.toList≤197 := by
    by_cases bip : (relation (inducedExterior G S)).Bipartite
    · obtain ⟨A,B,apart,cover,first,last⟩ := (oldExteriorSplit%) G S bip
      by_contra! many
      exact C13SixCutTwentyNine.excludes M W S A B floorW sub size apart cover first last out off
        avoid clique len (by omega) previous.2.2 (need.trans tally)
    have noCycle : ¬(inducedExterior G S).ContainsCycle 13 := by
      rintro ⟨w,inj,edges⟩
      let e := exteriorEmbedding S
      exact avoid ⟨e∘w,e.injective.comp inj,edges⟩
    have counted := C13CliqueSevenNonBipartite.paid (inducedExterior G S) (by omega) (by omega) bip noCycle
    rw [(oldExteriorEdges%) G S] at counted
    exact counted.trans ((congrArg C13CliqueSevenNonBipartite.cap size).le.trans (by decide +kernel))
  refine ⟨previous,cap29,?_⟩
  by_contra! denseW
  change 224<G.edgeCountIn W.toList at denseW
  have cap := previous.2.2
  have amount : G.edgeCountIn W.toList=225 := by omega
  apply C13SixRemainder225.forbidden G W floorW avoid amount previous.2.1 cap29
  intro A B _ cover quietA quietB
  have cutCap := previous.1 W (Finset.Subset.refl W) (Or.inr floorW) (from_shores G W A B cover quietA quietB)
  omega

#print axioms bounded
end Erdos556External.C13SixTwoDeletionBudget
