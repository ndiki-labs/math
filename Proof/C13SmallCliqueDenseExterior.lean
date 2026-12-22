module
import all C13ColourSmallCliqueProfileFrontier

/-! Christian Hissibini, private. A nearly complete bipartite exterior
cannot host many marked vertices. The ten-edge routes are constructed
inside the original dense block. -/
namespace Erdos556External.C13SmallCliqueDenseExterior

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SmallCliqueMarkedBlocks (clique)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SixNearCutBudget (inducedExterior exteriorEmbedding)
open C13SixGoodCut (kept totalDefect)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

def cutoff (w : Nat) : Nat := if w=22 then 121 else 130

private theorem thresholds : ∀ w : Fin 24,w.val=22 ∨ w.val=23 →
    C13SixLightCircumference.cap w.val<cutoff w.val := by decide +kernel

private theorem products : ∀ a b : Fin 24,a.val+b.val=22 ∨ a.val+b.val=23 →
    cutoff (a.val+b.val)≤a.val*b.val →
      9≤a.val ∧ 9≤b.val ∧ a.val*b.val-cutoff (a.val+b.val)≤2 := by decide +kernel

theorem sparse {n : Nat} {G : Graph n} (T : Triangular G) (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ k : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (k i) (k j)=true)
    (order : (exterior T).card=22 ∨ (exterior T).card=23) (many : 18≤(marked T).card) :
    G.edgeCountIn (exterior T).toList<cutoff (exterior T).card := by
  classical
  by_contra! high
  let W := exterior T
  let H := marked T
  let F := inducedExterior G W
  let tag := exteriorEmbedding W
  have size : W.card=22 ∨ W.card=23 := order
  have wLow : 13≤W.card := by rcases size with h|h <;> omega
  have wHigh : W.card≤23 := by rcases size with h|h <;> omega
  have density : C13SixLightCircumference.cap W.card<G.edgeCountIn W.toList :=
    (thresholds ⟨W.card,by omega⟩ size).trans_le high
  have exact : F.edgeCount=G.edgeCountIn W.toList := (oldExteriorEdges%) G W
  have bip : (relation F).Bipartite := by
    by_contra odd
    have noSeven : C13SixLightCircumference.NoSeven (relation F) := by
      rintro ⟨z,edges⟩
      let clip : Fin 6 ↪ Fin 7 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
      exact noSix ⟨(clip.trans z).trans tag,fun i j ne=>
        edges (clip i) (clip j) (fun eq=>ne (clip.injective eq))⟩
    have free : ¬F.ContainsCycle 13 := by
      rintro ⟨z,once,edges⟩
      exact avoid ⟨tag∘z,tag.injective.comp once,edges⟩
    have weak := C13SixLightCircumference.nonBipartite F wLow (by omega) noSeven odd free
    rw [exact] at weak
    exact (Nat.not_lt_of_ge weak) density
  obtain ⟨A,B,apart,cover,qa,qb⟩ := (oldExteriorSplit%) G W bip
  have edges := (denseThirtyCross%) G apart cover qa qb
  have total := Finset.card_union_of_disjoint apart
  rw [cover] at total
  have crossCap : directed G A B≤A.card*B.card := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have sum := Finset.sum_le_sum (s:=A) (fun x _=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) B))
    simpa [C13CliqueTenRowLedger.row] using sum
  have aFit : A.card<24 := by omega
  have bFit : B.card<24 := by omega
  obtain ⟨largeA,largeB,defect⟩ := products ⟨A.card,aFit⟩ ⟨B.card,bFit⟩ (by simpa only [←total] using size) (by
    change cutoff (A.card+B.card)≤A.card*B.card
    rw [←total]
    exact (high.trans_eq edges).trans crossCap)
  change 9≤A.card at largeA
  change 9≤B.card at largeB
  change A.card*B.card-cutoff (A.card+B.card)≤2 at defect
  have totalDefect : totalDefect G A B≤2 := by
    unfold totalDefect
    rw [←total] at defect
    rw [←edges]
    change cutoff W.card≤G.edgeCountIn W.toList at high
    omega
  have otherDefect : C13SixGoodCut.totalDefect G B A≤2 := by
    unfold C13SixGoodCut.totalDefect at *
    rwa [symmetric G B A,Nat.mul_comm B.card]
  have oneSide {U V : Finset (Fin n)} (disjoint : Disjoint U V) (join : U∪V=W)
      (room : 6≤(kept G U V 0).card) (far : 5≤V.card) : (H∩kept G U V 0).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x xHit y yHit
    by_contra different
    obtain ⟨xH,xGood⟩ := Finset.mem_inter.mp xHit
    obtain ⟨yH,yGood⟩ := Finset.mem_inter.mp yHit
    obtain ⟨P⟩ := C13SixGoodCut.even (r:=5) G disjoint 0 (by decide) room (by simpa using far) xGood yGood different
    have xMany := (Finset.mem_filter.mp xH).2
    have ySome : 0<(attachments G T.vertices y).card := by have := (Finset.mem_filter.mp yH).2;omega
    obtain ⟨i,j,ne,first,last⟩ := distinct_labels xMany ySome
    have anchors : 12≤clique T.a+10 := by unfold clique;omega
    exact avoid (forbidden_length G T.vertices T.complete anchors (by decide)
      ⟨x,y,i,j,ne,first,last,P.path,fun i=>
        (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
          (by
            change P.path.vertex i∈W
            rw [←join]
            exact P.contained i)⟩)
  have leftGood := C13SixGoodCut.size G A B 0
  have rightGood := C13SixGoodCut.size G B A 0
  simp only [Nat.zero_add,Nat.div_one] at leftGood rightGood
  have la := oneSide apart cover (by omega) (by omega)
  have lb := oneSide apart.symm (by rw [Finset.union_comm,cover]) (by omega) (by omega)
  have loss {U V : Finset (Fin n)} (deficit : C13SixGoodCut.totalDefect G U V≤2) :
      (U\kept G U V 0).card≤2 := by
    have good := C13SixGoodCut.size G U V 0
    simp only [Nat.zero_add,Nat.div_one] at good
    have sub : kept G U V 0⊆U := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset sub]
    omega
  have on {U V : Finset (Fin n)} (good : (H∩kept G U V 0).card≤1)
      (bad : (U\kept G U V 0).card≤2) : (H∩U).card≤3 := by
    have sub : H∩U⊆(H∩kept G U V 0)∪(U\kept G U V 0) := by
      intro x h
      obtain ⟨xH,xU⟩ := Finset.mem_inter.mp h
      by_cases fit : x∈kept G U V 0
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨xH,fit⟩)
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨xU,fit⟩)
    exact ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans (by omega)
  have lCap := on la (loss totalDefect)
  have rCap := on lb (loss otherDefect)
  have markedCover : (H∩A)∪(H∩B)=H := by
    ext x
    constructor
    · rintro xIn
      rcases Finset.mem_union.mp xIn with h|h <;> exact (Finset.mem_inter.mp h).1
    intro xH
    have xW : x∈W := (Finset.mem_filter.mp xH).1
    rcases Finset.mem_union.mp (cover.symm ▸ xW) with xA|xB
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨xH,xA⟩)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨xH,xB⟩)
  have tooMany := Finset.card_union_le (H∩A) (H∩B)
  rw [markedCover] at tooMany
  change 18≤H.card at many
  omega

#print axioms sparse
end Erdos556External.C13SmallCliqueDenseExterior
