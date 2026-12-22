module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13SixNearBipartiteExcluded
import all C13SixThirtyFastArithmetic

/-! Christian Hissibini, private. Apply the near-spanning cut exclusion
to the actual exterior of the six-clique return. -/
namespace Erdos556External.C13SixNearCutBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13CliqueNineShortBudget C13SixMarkedReturnDebits C13SixChordCount C13SixChordRowLimits
open C13SixThirtyFastArithmetic
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13BipartiteDefects
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "thirtyOneSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "thirtyOneRowBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))


/-- The induced graph uses the actual exterior vertex set in the colour block. -/
noncomputable def exteriorEmbedding {n : Nat} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  ⟨fun i=>(S.equivFin.symm i).val,fun _ _ eq=>S.equivFin.symm.injective (Subtype.ext eq)⟩

noncomputable def inducedExterior {n : Nat} (G : Graph n) (S : Finset (Fin n)) : Graph S.card :=
  G.induced (exteriorEmbedding S) (exteriorEmbedding S).injective

private theorem embeds_mem {n : Nat} (S : Finset (Fin n)) (i : Fin S.card) :
    exteriorEmbedding S i∈S := (S.equivFin.symm i).property

private theorem embeds_onto {n : Nat} (S : Finset (Fin n)) (x : Fin n) (hx : x∈S) :
    ∃ i,exteriorEmbedding S i=x :=
  ⟨S.equivFin ⟨x,hx⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)⟩

private theorem exactEdges {n : Nat} (G : Graph n) (S : Finset (Fin n)) :
    (inducedExterior G S).edgeCount=G.edgeCountIn S.toList := by
  classical
  let tag := exteriorEmbedding S
  unfold inducedExterior
  rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced tag tag.injective]
  apply G.edgeCountIn_perm
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map tag.injective) S.nodup_toList).mpr
  simp only [List.mem_map,List.mem_finRange,true_and,Finset.mem_toList]
  exact fun x=>⟨fun ⟨i,eq⟩=>eq ▸ embeds_mem S i,embeds_onto S x⟩

private theorem bipartition {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (bip : (relation (inducedExterior G S)).Bipartite) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧ A∪B=S ∧
      (∀ x∈A,∀ y∈A,G.adj x y≠true) ∧ (∀ x∈B,∀ y∈B,G.adj x y≠true) := by
  classical
  let tag := exteriorEmbedding S
  let F := inducedExterior G S
  change (relation F).Bipartite at bip
  have tagMem := embeds_mem S
  have tagOnto := embeds_onto S
  obtain ⟨p,proper⟩ := bip
  let A := (side p true).map tag
  let B := (side p false).map tag
  have apart : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,eq'⟩ := Finset.mem_map.mp hy
    have ij := tag.injective (eq.trans eq'.symm)
    subst j
    have a := (member p true i).mp hi
    have b := (member p false i).mp hj
    simp [a] at b
  have cover : A∪B=S := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · rintro (h|h)
      · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        exact tagMem i
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact tagMem i
    intro hx
    obtain ⟨i,rfl⟩ := tagOnto x hx
    cases eq : p i
    · exact Or.inr (Finset.mem_map.mpr ⟨i,(member p false i).mpr eq,rfl⟩)
    exact Or.inl (Finset.mem_map.mpr ⟨i,(member p true i).mpr eq,rfl⟩)
  have quiet (c : Bool) : ∀ x∈(side p c).map tag,∀ y∈(side p c).map tag,G.adj x y≠true := by
    intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact independent (relation F) p proper c i hi j hj e
  exact ⟨A,B,apart,cover,quiet true,quiet false⟩

def NearCutBounds {n : Nat} (G : Graph n) (W : Finset (Fin n)) : Prop :=
  (∀ S⊆W, S.card=30 ∨ S.card=31 →
    (relation (inducedExterior G S)).Bipartite → G.edgeCountIn S.toList≤208) ∧
  (∀ S⊆W, S.card=30 → G.edgeCountIn S.toList≤211) ∧
  G.edgeCountIn W.toList≤225

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

theorem bounded (G : Graph n)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (len : M.length=11) (order : n=49) :
    let W := (cliqueSet f)ᶜ\pathSet M
    G.edgeCountIn W.toList≤226 → NearCutBounds G W := by
  classical
  dsimp only
  intro capE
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
  change G.edgeCountIn W.toList≤226 at capE
  have need : 392≤G.edgeCount := by
    have exactFloor : C13OddRimBudget.manuscriptFloor n=392 :=
      (congrArg C13OddRimBudget.manuscriptFloor order).trans (by decide +kernel)
    rwa [←exactFloor]
  have capBip (S : Finset (Fin n)) (sub : S⊆W) (almost : S.card=30 ∨ S.card=31)
      (bip : (relation (inducedExterior G S)).Bipartite) : G.edgeCountIn S.toList≤208 := by
    obtain ⟨A,B,apart,cover,first,last⟩ := bipartition G S bip
    by_contra! many
    exact C13SixNearBipartiteExcluded.excludes M W S A B floorW sub almost apart cover first last out off
      avoid clique len (by omega) capE (need.trans tally)
  have cap30 (S : Finset (Fin n)) (sub : S⊆W) (size : S.card=30) : G.edgeCountIn S.toList≤211 := by
    by_cases bip : (relation (inducedExterior G S)).Bipartite
    · exact (capBip S sub (Or.inl size) bip).trans (by decide)
    have noCycle : ¬(inducedExterior G S).ContainsCycle 13 := by
      rintro ⟨w,inj,edges⟩
      let e := exteriorEmbedding S
      exact avoid ⟨e∘w,e.injective.comp inj,edges⟩
    have counted := C13CliqueSevenNonBipartite.paid (inducedExterior G S) (by omega) (by omega) bip noCycle
    rw [exactEdges G S] at counted
    exact counted.trans ((congrArg C13CliqueSevenNonBipartite.cap size).le.trans (by decide +kernel))
  refine ⟨capBip,cap30,?_⟩
  by_contra! denseW
  change 225<G.edgeCountIn W.toList at denseW
  have degree (z : Fin n) (hz : z∈W) : 15≤(row G W z).card := by
    let T := W.erase z
    have dis : Disjoint ({z} : Finset (Fin n)) T := Finset.disjoint_left.mpr (by
      intro x hx h
      have same := Finset.mem_singleton.mp hx
      subst x
      exact (Finset.notMem_erase _ _) h)
    have cover : ({z} : Finset (Fin n))∪T=W := by
      rw [Finset.singleton_union]
      exact Finset.insert_erase hz
    have edges := (thirtyOneSplit%) G {z} T dis
    rw [cover,directed_rows,Finset.sum_singleton,
      show G.edgeCountIn ({z} : Finset (Fin n)).toList=0 by simp [Graph.edgeCountIn,Graph.degreeIn]] at edges
    have tSize : T.card=30 := by
      have h := Finset.card_erase_add_one hz
      change T.card+1=W.card at h
      omega
    have reduced := cap30 T (Finset.erase_subset _ _) tSize
    have rowCap : (row G T z).card≤(row G W z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    omega
  have summed := Finset.sum_le_sum (s:=W) degree
  rw [Finset.sum_const,Nat.nsmul_eq_mul,floorW,←directed_rows,diagonal] at summed
  omega

#print axioms bounded
end Erdos556External.C13SixNearCutBudget
