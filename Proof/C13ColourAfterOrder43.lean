module
import all C13Order43ExteriorLedger
import all C13Order43ScalarChecks

/-! Christian Hissibini, private. Exclude the order-43 block by
carrying the real exterior, its contacts and its bipartite debt. -/
namespace Erdos556External.C13ColourAfterOrder43

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourTerminalTwoOrMixed (TwoOrMixed)
open C13SmallCliqueDenseRows (fixed)
open C13Order43ScalarChecks (costs dense_numeric)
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
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

private theorem middle_shapes : ∀ A : Fin 3,∀ q : Fin 12,q.val+11≤ceiling A 43 →
    ¬(A=0 ∧ q=0) → ¬(A=0 ∧ q=1 ∨ A=1 ∧ q=0) → ¬(A=2 ∧ q=3) →
    A=0 ∧ q=2 ∨ A=1 ∧ (q=1 ∨ q=2) ∨ A=2 ∧ (q=0 ∨ q=1 ∨ q=2) := by
  decide +kernel

private theorem cannot {n : Nat} {G : Graph n} {T : Triangular G} (at43 : n=43) (S : Survives T)
    (actualFloor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true) : False := by
  subst n
  change 371≤G.edgeCount at actualFloor
  let A := T.a
  let q := S.index
  let W := exterior T
  let e := G.edgeCountIn W.toList
  let P := pathSet T
  let K := cliqueSet T.vertices
  let c (z : Fin 43) := (row G (K∪P) z).card
  have sh : q.val+11=T.route.length := S.actual
  have pFit : q.val+11≤ceiling A 43 := sh.symm ▸ S.length
  obtain ⟨shape,_,_,_,_,_,_⟩ := C13SmallCliqueBudget.paid T S.debits q sh (by decide) avoid
  have wEq : W.card=43-clique A-(q.val+11)-1 := by
    have sub : C13SmallCliquePhysicalCut.marked T⊆W := Finset.filter_subset _ _
    have sizes := Finset.card_sdiff_of_subset sub
    change (C13SmallCliquePhysicalCut.light T).card=W.card-(C13SmallCliquePhysicalCut.marked T).card at sizes
    have h := Finset.card_le_card sub
    change clique A+T.route.length+1+(C13SmallCliquePhysicalCut.marked T).card+
      (C13SmallCliquePhysicalCut.light T).card=43 at shape
    rw [←sh] at shape
    omega
  obtain ⟨little,big,short,wide,highPair,fiveRare,sparse⟩ := costs A q pFit
  rw [←wEq] at little big wide highPair fiveRare sparse
  have brief : T.route.length≤20 := by omega
  by_cases first : A=0 ∧ q=0
  · obtain ⟨hA,hq⟩ := first
    exact C13Order43ExteriorLedger.triangle11 T hA (by rw [←sh,hq];decide) (wide.mpr ⟨hA,hq⟩) avoid actualFloor
  have width : W.card≤27 := by
    by_contra! huge
    exact first (wide.mp (by omega))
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
    have number := dense_numeric A q pFit (by change 43-clique A-(q.val+11)-1≤27;omega) ⟨a,by omega⟩
      (by change a≤43-clique A-(q.val+11)-1;omega) ⟨e,limit⟩
      (by change C13SixLightCircumference.cap (43-clique A-(q.val+11)-1)<e;rw [←wEq];exact dense)
      (by change e≤a*(43-clique A-(q.val+11)-1-a);rw [←wEq,show W.card-a=b by omega];exact paid)
    change fixed A q+e+6*(43-clique A-(q.val+11)-1)+(clique A-3)*
      (2+2*((a*(43-clique A-(q.val+11)-1-a)-e)/2))+8 <
        371+2*((43-clique A-(q.val+11)-1)-2*((a*(43-clique A-(q.val+11)-1-a)-e)/2)) at number
    rw [←wEq,show W.card-a=b by omega] at number
    change (C13SmallCliquePhysicalCut.marked T).card≤2+2*((a*b-e)/2) at marks
    have gain := Nat.mul_le_mul_left (clique A-3) marks
    change (clique A-3)*(C13SmallCliquePhysicalCut.marked T).card≤(clique A-3)*(2+2*((a*b-e)/2)) at gain
    change G.edgeCount+2*(W.card-2*((a*b-e)/2))≤fixed A q+e+6*W.card+
      (clique A-3)*(C13SmallCliquePhysicalCut.marked T).card+8 at bound
    clear * - actualFloor gain bound number
    omega

  by_cases high : A=0 ∧ q=1 ∨ A=1 ∧ q=0
  · obtain ⟨w27,cost,top⟩ := highPair high
    have upper : e≤170 := by omega
    rcases high with ⟨shape,q1⟩|⟨shape,q0⟩
    · let h : C13Order43MotifEmbedding.ModeOf T 1 := ⟨by rw [←sh,q1];decide,by change C13Order43MotifModel.clique 1=clique A;rw [shape];decide⟩
      exact C13Order43ExteriorLedger.sparse_high T h .triangle12 (Or.inl rfl) q sh cost w27 avoid actualFloor upper
    let h : C13Order43MotifEmbedding.ModeOf T 2 := ⟨by rw [←sh,q0];decide,by change C13Order43MotifModel.clique 2=clique A;rw [shape];decide⟩
    exact C13Order43ExteriorLedger.sparse_high T h .four11 (Or.inr rfl) q sh cost w27 avoid actualFloor upper
  by_cases rare : A=2 ∧ q=3
  · obtain ⟨w23,top⟩ := fiveRare rare
    exact C13Order43ExteriorLedger.five14 T rare.1 (by rw [←sh,rare.2];decide) w23 avoid actualFloor (by change e≤122;omega)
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
  have cEq (z : Fin 43) : c z=(attachments G T.vertices z).card+(C13SmallCliqueEarGeometry.slots T.route z).card := by
    unfold c row
    rw [Finset.filter_union,Finset.card_union_of_disjoint (K_P.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact congrArg₂ (·+·)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T z)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount) T z)
  have oldFee (z : Fin 43) (hz : z∈W) : c z≤clique A+3 := by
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

  have middle := middle_shapes A q pFit first high rare
  have modeFee (m : Fin 6) (h : C13Order43MotifEmbedding.ModeOf T m)
      {z : Fin 43} (hz : z∈W) : c z≤C13Order43MotifModel.cap m := by
    have h := C13Order43MotifPaid.row_le h hz avoid
    rwa [C13Order43MotifPaid.contactCount] at h
  have thin (z : Fin 43) (hz : z∈W)
      (shape : (A=1 ∧ q=1) ∨ (A=2 ∧ q=2)) : c z≤clique A+2 := by
    rw [cEq]
    by_cases many : 2≤(attachments G T.vertices z).card
    · let mark : z∈C13SmallCliquePhysicalCut.marked T := Finset.mem_filter.mpr ⟨hz,many⟩
      have hShape : (A=1 ∧ T.route.length=12) ∨ (A=2 ∧ T.route.length=13) := by
        rcases shape with ⟨a,b⟩|⟨a,b⟩
        · exact Or.inl ⟨a,by rw [←sh,b];decide⟩
        exact Or.inr ⟨a,by rw [←sh,b];decide⟩
      have slots := C13Order42ThinSlots.paid T avoid mark hShape
      have k := (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
        G T.vertices T.complete T.maximal
        ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
      change (attachments G T.vertices z).card≤clique A-1 at k
      have kPos : 3≤clique A := by unfold clique;omega
      omega
    have aPos : 4≤clique A := by rcases shape with ⟨a,_⟩|⟨a,_⟩ <;> rw [a] <;> decide
    by_cases pos : 0<(attachments G T.vertices z).card
    · have bound := C13SmallCliqueRowBounds.attached_row T (by omega) hz pos
      omega
    have bound := C13SmallCliqueRowBounds.any T (by omega) hz
    omega
  have paid (z : Fin 43) (hz : z∈W) : c z≤(if A=2 ∧ q=2 then 7 else 6) := by
    rcases middle with ⟨a,p⟩|⟨a,p|p⟩|⟨a,p|p|p⟩
    · have c := oldFee z hz
      have bad : ¬(A=2 ∧ q=2) := by rintro ⟨atA,_⟩;exact (by decide : 0≠(2 : Fin 3)) (a.symm.trans atA)
      rw [ite_eq_right bad]
      simpa [a,clique] using c
    · have bad : ¬(A=2 ∧ q=2) := by rintro ⟨atA,_⟩;exact (by decide : 1≠(2 : Fin 3)) (a.symm.trans atA)
      rw [ite_eq_right bad]
      simpa [a,clique] using thin z hz (Or.inl ⟨a,p⟩)
    · have bad : ¬(A=2 ∧ q=2) := by rintro ⟨atA,_⟩;exact (by decide : 1≠(2 : Fin 3)) (a.symm.trans atA)
      rw [ite_eq_right bad]
      exact modeFee 3 ⟨by rw [←sh,p];decide,by change C13Order43MotifModel.clique 3=clique A;rw [a];decide⟩ hz
    · have bad : ¬(A=2 ∧ q=2) := by rintro ⟨_,atQ⟩;exact (by decide : 0≠(2 : Fin 12)) (p.symm.trans atQ)
      rw [ite_eq_right bad]
      let h : C13Order41ContactEmbedding.ModeOf T 2 :=
        ⟨by rw [←sh,p];decide,by change C13Order41ContactModel.clique 2=clique A;rw [a];decide⟩
      have c := C13Order41ContactPaid.small_row h (by decide) hz avoid
      rw [C13Order41ContactPaid.contactCount] at c
      exact Nat.le_of_lt_succ c
    · have bad : ¬(A=2 ∧ q=2) := by rintro ⟨_,atQ⟩;exact (by decide : 1≠(2 : Fin 12)) (p.symm.trans atQ)
      rw [ite_eq_right bad]
      exact modeFee 4 ⟨by rw [←sh,p];decide,by change C13Order43MotifModel.clique 4=clique A;rw [a];decide⟩ hz
    rw [ite_eq_left ⟨a,p⟩]
    simpa [a,clique] using thin z hz (Or.inr ⟨a,p⟩)
  have pay : (∑ z∈W,c z)≤(if A=2 ∧ q=2 then 7*W.card else 6*W.card) := by
    have upper := Finset.sum_le_sum (s:=W) paid
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at upper
    by_cases large : A=2 ∧ q=2
    · rw [ite_eq_left large] at upper ⊢
      exact upper
    rw [ite_eq_right large] at upper ⊢
    exact upper
  have stop := sparse middle
  clear * - actualFloor ledger dense stop pay
  omega

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 44≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (TwoOrMixed G))) := by
  obtain ⟨c,D,B,member,prior,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourTerminalTwoOrMixed.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,noStable,noSix,shape⟩
  by_contra! short
  have eq : B.order=43 := by omega
  rcases shape with ⟨T,⟨S⟩⟩|⟨order,_⟩
  · exact cannot eq S floor noCycle noSix
  omega

#print axioms reduce
end Erdos556External.C13ColourAfterOrder43

