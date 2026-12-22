module
import all C13Order42Dense27
import all C13Order42Sparse27
import all C13Order42ThinSlots
import all C13ColourAfterOrder41AndThree

/-! Christian Hissibini, private. Exclude block order 42 in the
actual colouring using fixed return contacts and dense-side bounds. -/
namespace Erdos556External.C13ColourAfterOrder42

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourAfterThreePentagons (TerminalAfterThree)
open C13SmallCliqueDenseRows (fixed)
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
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem dense_numeric : ∀ a : Fin 3,∀ q : Fin 12,q.val+11≤ceiling a 42 →
    let w := 42-clique a-(q.val+11)-1
    w≤27 → ∀ s : Fin 28,s.val≤w → ∀ e : Fin 183,
    C13SixLightCircumference.cap w<e.val → e.val≤s.val*(w-s.val) →
    let debt := (s.val*(w-s.val)-e.val)/2
    fixed a q+e.val+6*w+(clique a-3)*(2+2*debt)+8 <364+2*(w-2*debt) := by decide +kernel

private theorem costs : ∀ a : Fin 3,∀ q : Fin 12,q.val+11≤ceiling a 42 →
    let w := 42-clique a-(q.val+11)-1
    23≤w ∧ w≤27 ∧ q.val≤2 ∧ (w=27↔a=0 ∧ q=0) ∧
    ((a≠0 ∨ q≠0) → fixed a q+C13SixLightCircumference.cap w+(if a=2 ∧ q≠0 then 7*w else 6*w)<364) := by
  decide +kernel

private theorem cannot {n : Nat} {G : Graph n} {T : Triangular G} (at42 : n=42) (S : Survives T)
    (actualFloor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true) : False := by
  subst n
  change 364≤G.edgeCount at actualFloor
  let A := T.a
  let q := S.index
  let W := exterior T
  let e := G.edgeCountIn W.toList
  let P := pathSet T
  let K := cliqueSet T.vertices
  let c (z : Fin 42) := (row G (K∪P) z).card
  have sh : q.val+11=T.route.length := S.actual
  have pFit : q.val+11≤ceiling A 42 := sh.symm ▸ S.length
  obtain ⟨shape,_,_,_,_,_,_⟩ := C13SmallCliqueBudget.paid T S.debits q sh (by decide) avoid
  have wEq : W.card=42-clique A-(q.val+11)-1 := by
    have sub : C13SmallCliquePhysicalCut.marked T⊆W := Finset.filter_subset _ _
    have sizes := Finset.card_sdiff_of_subset sub
    change (C13SmallCliquePhysicalCut.light T).card=W.card-(C13SmallCliquePhysicalCut.marked T).card at sizes
    have h := Finset.card_le_card sub
    change clique A+T.route.length+1+(C13SmallCliquePhysicalCut.marked T).card+
      (C13SmallCliquePhysicalCut.light T).card=42 at shape
    rw [←sh] at shape
    omega
  obtain ⟨little,big,short,wide,sparse⟩ := costs A q pFit
  rw [←wEq] at little big wide sparse
  have brief : T.route.length≤20 := by omega
  by_cases dense : C13SixLightCircumference.cap W.card<e
  · obtain ⟨a,b,ab,paid,marks,bound⟩ := C13Order42Dense27.paid T q sh brief avoid noSix
      ((by decide : 22≤23).trans little) big dense
    change a+b=W.card at ab
    have limit : e<183 := by
      have valid := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
      have lookup : ∀ w : Fin 28,C13SmallCliqueExteriorCaps.cap w.val≤182 := by decide +kernel
      have up := lookup ⟨W.card,by omega⟩
      change C13SmallCliqueExteriorCaps.cap W.card≤182 at up
      change e≤C13SmallCliqueExteriorCaps.cap W.card at valid
      omega
    have number := dense_numeric A q pFit (by rw [←wEq];exact big) ⟨a,by omega⟩
      (by change a≤42-clique A-(q.val+11)-1;omega) ⟨e,limit⟩
      (by change C13SixLightCircumference.cap (42-clique A-(q.val+11)-1)<e;rw [←wEq];exact dense)
      (by change e≤a*(42-clique A-(q.val+11)-1-a);rw [←wEq,show W.card-a=b by omega];exact paid)
    change fixed A q+e+6*(42-clique A-(q.val+11)-1)+(clique A-3)*
      (2+2*((a*(42-clique A-(q.val+11)-1-a)-e)/2))+8 <
        364+2*((42-clique A-(q.val+11)-1)-2*((a*(42-clique A-(q.val+11)-1-a)-e)/2)) at number
    rw [←wEq,show W.card-a=b by omega] at number
    change (C13SmallCliquePhysicalCut.marked T).card≤2+2*((a*b-e)/2) at marks
    have gain := Nat.mul_le_mul_left (clique A-3) marks
    change (clique A-3)*(C13SmallCliquePhysicalCut.marked T).card≤(clique A-3)*(2+2*((a*b-e)/2)) at gain
    change G.edgeCount+2*(W.card-2*((a*b-e)/2))≤fixed A q+e+6*W.card+
      (clique A-3)*(C13SmallCliquePhysicalCut.marked T).card+8 at bound
    clear * - actualFloor gain bound number
    omega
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
  have cEq (z : Fin 42) : c z=(attachments G T.vertices z).card+(C13SmallCliqueEarGeometry.slots T.route z).card := by
    unfold c row
    rw [Finset.filter_union,Finset.card_union_of_disjoint (K_P.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact congrArg₂ (·+·)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T z)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount) T z)
  have oldFee (z : Fin 42) (hz : z∈W) : c z≤clique A+3 := by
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
  have casesA : A=0 ∨ A=1 ∨ A=2 := (by decide +kernel : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) A
  have casesQ : q=0 ∨ q=1 ∨ q=2 := by
    by_cases eq : q.val=0
    · exact Or.inl (Fin.ext eq)
    by_cases one : q.val=1
    · exact Or.inr (Or.inl (Fin.ext one))
    exact Or.inr (Or.inr (Fin.ext (by omega)))
  have feeFirst (cls : A=1 ∨ A=2) (return11 : q=0) (z : Fin 42) (hz : z∈W) : c z≤6 := by
    have p : T.route.length=11 := by rw [←sh,return11];decide
    rcases cls with hA|hA
    · let h : C13Order41ContactEmbedding.ModeOf T 1 := ⟨p.symm,by change C13Order41ContactModel.clique 1=clique A;rw [hA];decide⟩
      have pay := C13Order41ContactPaid.small_row h (by decide) hz avoid
      rw [C13Order41ContactPaid.contactCount] at pay
      exact Nat.le_of_lt_succ pay
    let h : C13Order41ContactEmbedding.ModeOf T 2 := ⟨p.symm,by change C13Order41ContactModel.clique 2=clique A;rw [hA];decide⟩
    have pay := C13Order41ContactPaid.small_row h (by decide) hz avoid
    rw [C13Order41ContactPaid.contactCount] at pay
    exact Nat.le_of_lt_succ pay
  have feeThin (cases : (A=1 ∧ q=1) ∨ (A=2 ∧ q=2))
      (z : Fin 42) (hz : z∈W) : c z≤clique A+2 := by
    rw [cEq]
    have k := (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal
      ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz)
    change (attachments G T.vertices z).card≤clique A-1 at k
    have aMin : 4≤clique A := by
      rcases cases with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> decide
    by_cases many : 2≤(attachments G T.vertices z).card
    · have hit : z∈C13SmallCliquePhysicalCut.marked T := Finset.mem_filter.mpr ⟨hz,many⟩
      have proper : (T.a=1 ∧ T.route.length=12) ∨ (T.a=2 ∧ T.route.length=13) := by
        rw [←sh]
        rcases cases with ⟨a,q⟩|⟨a,q⟩
        · exact Or.inl ⟨a,by rw [q];decide⟩
        exact Or.inr ⟨a,by rw [q];decide⟩
      have p := C13Order42ThinSlots.paid T avoid hit proper
      omega
    by_cases pos : 0<(attachments G T.vertices z).card
    · have p := C13SmallCliqueRowBounds.attached_row T (by omega) hz pos
      omega
    have p := C13SmallCliqueRowBounds.any T (by omega) hz
    omega
  have feeSecond (cls : A=2) (return12 : q=1) (z : Fin 42) (hz : z∈W) : c z≤7 := by
    have p : T.route.length=12 := by rw [←sh,return12];decide
    let h : C13Order41ContactEmbedding.ModeOf T 3 := ⟨p.symm,by change C13Order41ContactModel.clique 3=clique A;rw [cls];decide⟩
    have pay := C13Order41ContactPaid.small_row h (by decide) hz avoid
    rw [C13Order41ContactPaid.contactCount] at pay
    exact Nat.le_of_lt_succ pay
  by_cases special : A=0 ∧ q=0
  · obtain ⟨hA,hq⟩ := special
    have top : W.card=27 := wide.mpr ⟨hA,hq⟩
    have p : T.route.length=11 := by rw [←sh,hq];decide
    have few : e≤170 := by
      have cap : C13SixLightCircumference.cap 27=170 := by decide +kernel
      rw [top,cap] at dense
      omega
    exact C13Order42Sparse27.excludes T hA p top avoid stable actualFloor few
  have paid (z : Fin 42) (hz : z∈W) : c z≤(if A=2 ∧ q≠0 then 7 else 6) := by
    by_cases third : q=0
    · rw [ite_eq_right (fun hi=>hi.2 third)]
      exact feeFirst (casesA.elim (fun a=>(special ⟨a,third⟩).elim) id) third z hz
    rcases casesA with a|a|a
    · have bad : A≠2 := by rw [a];decide
      rw [ite_eq_right (fun hi=>bad hi.1)]
      have row := oldFee z hz
      simpa [a,clique] using row
    · have second : q=1 := by
        have exact : ceiling A 42=12 := by rw [a];decide
        rw [exact] at pFit
        exact Fin.ext (by have nz : q.val≠0 := fun e=>third (Fin.ext e);omega)
      have bad : A≠2 := by rw [a];decide
      rw [ite_eq_right (fun hi=>bad hi.1)]
      have row := feeThin (Or.inl ⟨a,second⟩) z hz
      simpa [a,clique] using row
    rw [ite_eq_left ⟨a,third⟩]
    rcases casesQ.resolve_left third with q1|q2
    · exact feeSecond a q1 z hz
    have row := feeThin (Or.inr ⟨a,q2⟩) z hz
    simpa [a,clique] using row
  have pay : (∑ z∈W,c z) ≤ (if A=2 ∧ q≠0 then 7*W.card else 6*W.card) := by
    have upper := Finset.sum_le_sum (s:=W) paid
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at upper
    by_cases large : A=2 ∧ q≠0
    · rw [ite_eq_left large] at upper ⊢
      exact upper
    rw [ite_eq_right large] at upper ⊢
    exact upper
  have outside : A≠0 ∨ q≠0 := by
    by_cases h : A=0
    · exact Or.inr (fun eq=>special ⟨h,eq⟩)
    exact Or.inl h
  have stop := sparse outside
  omega

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 43≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (TerminalAfterThree G))) := by
  obtain ⟨c,D,B,member,prior,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourAfterOrder41AndThree.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,noStable,noSix,shape⟩
  by_contra! short
  have eq : B.order=42 := by omega
  rcases shape with ⟨T,⟨S⟩⟩|⟨order,_⟩
  · exact cannot eq S floor noCycle noStable noSix
  omega

#print axioms reduce
end Erdos556External.C13ColourAfterOrder42

