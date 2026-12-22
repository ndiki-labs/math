module
import all C13ColourAfterOrder43
import all C13Order44ScalarChecks
import all C13Order44Triangle11
import all C13Order44DenseFees
import all C13Order44Sparse28
import all C13Order44CrownLedger
import all C13Order44Five14

/-! Christian Hissibini, private. Exclude the order-44 block by
carrying the real exterior, its contacts and its bipartite debt. -/
namespace Erdos556External.C13ColourAfterOrder44

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C13SmallCliqueDenseRows (fixed)
open C13Order44ScalarChecks (costs dense_numeric basicRowCap chargeWidth)
open C13SmallCliqueProfileNumbers (ceiling)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem cannot {n : Nat} {G : Graph n} {T : Triangular G} (at44 : n=44) (S : Survives T)
    (actualFloor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true) : False := by
  subst n
  change 377≤G.edgeCount at actualFloor
  let A := T.a
  let q := S.index
  let W := exterior T
  let e := G.edgeCountIn W.toList
  let P := pathSet T
  let K := cliqueSet T.vertices
  let c (z : Fin 44) := (row G (K∪P) z).card
  have sh : q.val+11=T.route.length := S.actual
  have pFit : q.val+11≤ceiling A 44 := sh.symm ▸ S.length
  obtain ⟨shape,_,_,_,_,_,_⟩ := C13SmallCliqueBudget.paid T S.debits q sh (by decide) avoid
  have wEq : W.card=44-clique A-(q.val+11)-1 := by
    have sub : C13SmallCliquePhysicalCut.marked T⊆W := Finset.filter_subset _ _
    have sizes := Finset.card_sdiff_of_subset sub
    change (C13SmallCliquePhysicalCut.light T).card=W.card-(C13SmallCliquePhysicalCut.marked T).card at sizes
    have h := Finset.card_le_card sub
    change clique A+T.route.length+1+(C13SmallCliquePhysicalCut.marked T).card+
      (C13SmallCliquePhysicalCut.light T).card=44 at shape
    rw [←sh] at shape
    omega
  obtain ⟨little,big,short,wide,highPair,crown27,crown25,five14,sparseBasic⟩ := costs A q pFit
  unfold chargeWidth at little big wide highPair crown27 crown25 five14 sparseBasic
  rw [←wEq] at little big wide highPair crown27 crown25 five14 sparseBasic
  have brief : T.route.length≤20 := by omega
  by_cases first : A=0 ∧ q=0
  · obtain ⟨asTri,q0⟩ := first
    exact C13Order44Triangle11.excludes T asTri (by rw [←sh,q0];decide)
      (wide.mpr ⟨asTri,q0⟩) avoid actualFloor
  by_cases second : A=0 ∧ q=1 ∨ A=1 ∧ q=0
  · have w28 := highPair.mpr second
    have split : 184≤e ∨ e≤183 := by omega
    rcases second with ⟨asTri,q1⟩|⟨asFour,q0⟩
    · have length : T.route.length=12 := by rw [←sh,q1];decide
      rcases split with dense|sparse
      · exact C13Order44DenseFees.triangle12 T asTri length w28 avoid noSix actualFloor dense
      let h : C13Order43MotifEmbedding.ModeOf T 1 :=
        ⟨length.symm,by change C13Order43MotifModel.clique 1=clique A;rw [asTri];decide⟩
      exact C13Order44Sparse28.sparse_high T h .triangle12 (.inl rfl) q sh
        (show fixed T.a q≤48 by rw [show T.a=A from rfl,asTri,q1];decide)
        (by decide) w28 avoid actualFloor sparse
    have length : T.route.length=11 := by rw [←sh,q0];decide
    rcases split with dense|sparse
    · exact C13Order44DenseFees.four11 T asFour length w28 avoid noSix actualFloor dense
    let h : C13Order43MotifEmbedding.ModeOf T 2 :=
      ⟨length.symm,by change C13Order43MotifModel.clique 2=clique A;rw [asFour];decide⟩
    exact C13Order44Sparse28.sparse_high T h .four11 (.inr rfl) q sh
      (show fixed T.a q≤49 by rw [show T.a=A from rfl,asFour,q0];decide)
      (by decide) w28 avoid actualFloor sparse
  have width : W.card≤27 := by
    by_contra! huge
    rcases (show W.card=28 ∨ W.card=29 by omega) with h|h
    · exact second (highPair.mp h)
    exact first (wide.mp h)
  by_cases crown : A=2 ∧ q=0
  · have len : T.route.length=11 := by rw [←sh,crown.2];decide
    have w27 := (crown27 (Or.inr (Or.inr crown))).1
    by_cases numerous : 171≤e
    · exact C13Order44CrownLedger.denseEleven T crown.1 len w27 avoid noSix actualFloor numerous
    exact C13Order44CrownLedger.eleven T crown.1 len w27 avoid actualFloor (by change e≤170;omega)
  have noFiveEleven := crown
  by_cases dense : C13SixLightCircumference.cap W.card<e
  · obtain ⟨a,b,ab,paid,marks,bound⟩ := C13Order42Dense27.paid T q sh brief avoid noSix
      ((by decide : 22≤23).trans little) width dense
    change a+b=W.card at ab
    have limit : e<183 := by
      have valid := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
      have lookup : ∀ w : Fin 28,C13SmallCliqueExteriorCaps.cap w.val≤182 := by decide +kernel
      have up := lookup ⟨W.card,by omega⟩
      change C13SmallCliqueExteriorCaps.cap W.card≤182 at up
      change e≤C13SmallCliqueExteriorCaps.cap W.card at valid
      omega
    have number := dense_numeric A q pFit (by change 44-clique A-(q.val+11)-1≤27;omega) noFiveEleven ⟨a,by omega⟩
      (by change a≤44-clique A-(q.val+11)-1;omega) ⟨e,limit⟩
      (by change C13SixLightCircumference.cap (44-clique A-(q.val+11)-1)<e;rw [←wEq];exact dense)
      (by change e≤a*(44-clique A-(q.val+11)-1-a);rw [←wEq,show W.card-a=b by omega];exact paid)
    change fixed A q+e+6*(44-clique A-(q.val+11)-1)+(clique A-3)*
      (2+2*((a*(44-clique A-(q.val+11)-1-a)-e)/2))+8 <
        377+2*((44-clique A-(q.val+11)-1)-2*((a*(44-clique A-(q.val+11)-1-a)-e)/2)) at number
    rw [←wEq,show W.card-a=b by omega] at number
    change (C13SmallCliquePhysicalCut.marked T).card≤2+2*((a*b-e)/2) at marks
    have gain := Nat.mul_le_mul_left (clique A-3) marks
    change (clique A-3)*(C13SmallCliquePhysicalCut.marked T).card≤(clique A-3)*(2+2*((a*b-e)/2)) at gain
    change G.edgeCount+2*(W.card-2*((a*b-e)/2))≤fixed A q+e+6*W.card+
      (clique A-3)*(C13SmallCliquePhysicalCut.marked T).card+8 at bound
    clear * - actualFloor gain bound number
    omega

  have eCap : e≤C13SixLightCircumference.cap W.card := by omega
  by_cases third : A=0 ∧ q=2 ∨ A=1 ∧ q=1
  · have ⟨w27,cap⟩ := crown27 (third.elim Or.inl (fun eq=>Or.inr (Or.inl eq)))
    rcases third with ⟨a0,q2⟩|⟨a1,q1⟩
    · exact C13Order44CrownLedger.triangle13 T a0 (by rw [←sh,q2];decide) w27 avoid actualFloor (by change e≤170;omega)
    exact C13Order44CrownLedger.four12 T a1 (by rw [←sh,q1];decide) w27 avoid actualFloor (by change e≤170;omega)
  by_cases rare : A=2 ∧ q=2
  · have ⟨w25,cap⟩ := crown25 rare
    exact C13Order44CrownLedger.thirteen T rare.1 (by rw [←sh,rare.2];decide) w25 avoid actualFloor
      (by change e≤145;omega)
  by_cases fifth : A=2 ∧ q=3
  · have ⟨w24,cap⟩ := five14 fifth
    exact C13Order44Five14.excludes T fifth.1 (by rw [←sh,fifth.2];decide) w24 avoid actualFloor
      (by change e≤133;omega)
  have basic : (A=1 ∧ (q=2 ∨ q=3) ∨ A=2 ∧ (q=1 ∨ q=4)) := by
    rcases C13Order44ScalarChecks.shapes A q pFit with ⟨a,p|p|p⟩|⟨a,p|p|p|p⟩|⟨a,p|p|p|p|p⟩
    · exact (first ⟨a,p⟩).elim
    · exact (second (.inl ⟨a,p⟩)).elim
    · exact (third (.inl ⟨a,p⟩)).elim
    · exact (second (.inr ⟨a,p⟩)).elim
    · exact (third (.inr ⟨a,p⟩)).elim
    · exact .inl ⟨a,.inl p⟩
    · exact .inl ⟨a,.inr p⟩
    · exact (crown ⟨a,p⟩).elim
    · exact .inr ⟨a,.inl p⟩
    · exact (rare ⟨a,p⟩).elim
    · exact (fifth ⟨a,p⟩).elim
    exact .inr ⟨a,.inr p⟩
  have base := (earOld% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount)
    T q sh avoid
  have K_P : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have ledger : G.edgeCount≤fixed A q+e+(∑ z∈W,c z) := by
    have add : directed G W K+directed G W P=directed G W (K∪P) := by
      rw [C13PartitionEdgeLedger.symmetric G W K,C13PartitionEdgeLedger.symmetric G W P,
        C13PartitionEdgeLedger.symmetric G W (K∪P),directed_rows,directed_rows,directed_rows,
        Finset.sum_union K_P]
    change G.edgeCount≤fixed A q+e+(directed G W K+directed G W P) at base
    rw [add,directed_rows] at base
    exact base
  have cEq (z : Fin 44) : c z=(attachments G T.vertices z).card+(C13SmallCliqueEarGeometry.slots T.route z).card := by
    unfold c row
    rw [Finset.filter_union,Finset.card_union_of_disjoint (K_P.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact congrArg₂ (·+·)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T z)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount) T z)
  have oldFee (z : Fin 44) (hz : z∈W) : c z≤clique A+3 := by
    rw [cEq]
    have k := (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
    change (attachments G T.vertices z).card≤clique A-1 at k
    have small : 3≤clique A := by unfold clique;omega
    by_cases many : 2≤(attachments G T.vertices z).card
    · have hit : z∈C13SmallCliquePhysicalCut.marked T := Finset.mem_filter.mpr ⟨hz,many⟩
      have p := C13SmallCliqueRowBounds.marked_row T (by omega) hit
      omega
    by_cases pos : 0<(attachments G T.vertices z).card
    · have p := C13SmallCliqueRowBounds.attached_row T (by omega) hz pos
      omega
    have p := C13SmallCliqueRowBounds.any T (by omega) hz
    omega

  have rowCap (z : Fin 44) (hz : z∈W) : c z≤basicRowCap A q := by
    rcases basic with ⟨a,h|h⟩|⟨a,h|h⟩
    · have view : C13Order43MotifEmbedding.ModeOf T 3 :=
        ⟨by rw [←sh,h];decide,by change C13Order43MotifModel.clique 3=clique A;rw [a];decide⟩
      have bound := C13Order43MotifPaid.row_le view hz avoid
      rw [C13Order43MotifPaid.contactCount] at bound
      change c z ≤ 6 at bound
      simpa [a,h,basicRowCap] using bound
    · simpa [a,h,basicRowCap,clique] using oldFee z hz
    · have view : C13Order43MotifEmbedding.ModeOf T 4 :=
        ⟨by rw [←sh,h];decide,by change C13Order43MotifModel.clique 4=clique A;rw [a];decide⟩
      have bound := C13Order43MotifPaid.row_le view hz avoid
      rw [C13Order43MotifPaid.contactCount] at bound
      change c z ≤ 6 at bound
      simpa [a,h,basicRowCap] using bound
    simpa [a,h,basicRowCap,clique] using oldFee z hz
  have fees := Finset.sum_le_sum rowCap
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at fees
  have bill := sparseBasic basic
  clear * - actualFloor ledger eCap fees bill
  omega

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 45≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,prior,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourAfterOrder43.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,noStable,noSix,shape⟩
  by_contra! short
  have eq : B.order=44 := by omega
  rcases shape with ⟨T,⟨S⟩⟩|⟨order,_⟩
  · exact cannot eq S floor noCycle noSix
  omega

#print axioms reduce
end Erdos556External.C13ColourAfterOrder44

