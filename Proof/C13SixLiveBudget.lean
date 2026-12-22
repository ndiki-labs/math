module
import all C13SixLiveRims
import all C13SixThirtyFastArithmetic

/-! Christian Hissibini, private. Couple the actual exterior of a six-clique return
with its contacts and the surviving marked vertices. -/
namespace Erdos556External.C13SixLiveBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13CliqueNineShortBudget C13SixMarkedReturnDebits C13SixChordCount C13SixChordRowLimits
open C13SixThirtyFastArithmetic
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13SixChordCount C13SixActiveChain
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

theorem accounts (G : Graph n)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (len : M.length=11) (order : n=49) :
    let W := (cliqueSet f)ᶜ\pathSet M
    W.card=31 ∧ (∀ x∈W,x∉Set.range f) ∧ (∀ x∈W,x∉Set.range M.route.path.vertex) ∧
      ∃ t : Fin 6,(t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧
          C13CliqueSixChordBudget.touch M (by omega) a c) ∧
        392≤fixed 11 (marked G f W).card (ends M) t+
          (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList := by
  classical
  have long : 11≤M.length := by omega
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
  obtain ⟨t,pEdges,chords⟩ := C13SixChordCount.paid M long
  change G.edgeCountIn P.toList≤M.length+chordCap t at pEdges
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
  have tally : G.edgeCount≤ fixed 11 H.card j t+
      (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+G.edgeCountIn W.toList := by
    rw [fee]
    change G.edgeCount≤15+11+chordCap t+C13SixEndsDebit.cap 11 j+4*H.card+
      ((∑ x∈W,(slots M x).card)+(W.filter (fun x=>0<(attachments G f x).card)).card)+G.edgeCountIn W.toList
    rw [len] at pEdges endBudget
    omega
  have realFloor : C13OddRimBudget.manuscriptFloor n=392 :=
    (congrArg C13OddRimBudget.manuscriptFloor order).trans (by decide +kernel)
  rw [realFloor] at dense
  exact ⟨floorW,out,off,t,chords,dense.trans tally⟩

theorem marked_exists (G : Graph n)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (len : M.length=11) (order : n=49) :
    let W := (cliqueSet f)ᶜ\pathSet M
    G.edgeCountIn W.toList≤223 →
      1≤(marked G f W).card ∧ (28≤(live G (f:=f) W).card → G.edgeCountIn W.toList≤208) := by
  classical
  dsimp only
  intro cap
  let W := (cliqueSet f)ᶜ\pathSet M
  obtain ⟨width,out,off,t,_,billed⟩ := accounts G dense avoid f clique noSeven M len order
  change W.card=31 at width
  have long : 11≤M.length := by omega
  have capped (h : 28≤(live G (f:=f) W).card) : G.edgeCountIn W.toList≤208 := by
    by_contra! e
    exact C13SixLiveRims.excludes M long W width out avoid h (by omega)
  refine ⟨?_,capped⟩
  by_contra! none
  have empty : (marked G f W).card=0 := by
    change (marked G f W).card<1 at none
    omega
  have rooms := C13SixFourExcess.paid M long W out off
  change (∑ x∈W,(slots M x).card)≤3*W.card+4 at rooms
  have code : ∀ j : Fin 3,∀ t : Fin 6,fixed 11 0 j.val t≤44 := by decide +kernel
  have want := code ⟨ends M,Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)⟩ t
  change fixed 11 0 (ends M) t≤44 at want
  change 392≤fixed 11 (marked G f W).card (ends M) t+
    (∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0)))+
      G.edgeCountIn W.toList at billed
  rw [empty] at billed
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at billed
  change 392≤fixed 11 0 (ends M) t+
    ((∑ x∈W,(slots M x).card)+(live G (f:=f) W).card)+G.edgeCountIn W.toList at billed
  change G.edgeCountIn W.toList≤223 at cap
  have active : 28≤(live G (f:=f) W).card := by omega
  have e := capped active
  have fit : (live G (f:=f) W).card≤31 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq width
  omega

#print axioms accounts
#print axioms marked_exists
end Erdos556External.C13SixLiveBudget
