module
import all C13Order41Dense26
import all C13Order41ContactPaid
import all C13ColourAfterOrder40

/-! Christian Hissibini, private. Exclude block order 41 in the
actual colouring using fixed return contacts and dense-side bounds. -/
namespace Erdos556External.C13ColourAfterOrder41

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13ColourPentagonFrontier (Terminal)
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

private theorem dense_numeric : ∀ a : Fin 3,∀ q : Fin 12,q.val+11≤ceiling a 41 →
    let w := 41-clique a-(q.val+11)-1
    w≤25 → ∀ s : Fin 27,s.val≤w → ∀ e : Fin 170,
    C13SixLightCircumference.cap w<e.val → e.val≤s.val*(w-s.val) →
    let debt := (s.val*(w-s.val)-e.val)/2
    fixed a q+e.val+6*w+(clique a-3)*(2+2*debt)+8 <356+2*(w-2*debt) := by decide +kernel

private theorem costs : ∀ a : Fin 3,∀ q : Fin 12,q.val+11≤ceiling a 41 →
    let w := 41-clique a-(q.val+11)-1
    23≤w ∧ w≤26 ∧ q.val≤1 ∧ (w=26↔a=0 ∧ q=0) ∧
    ((a≠0 ∨ q≠0) → fixed a q+C13SixLightCircumference.cap w+(if q=0 then 6*w else 7*w)<356) := by
  decide +kernel

private theorem cannot {n : Nat} {G : Graph n} {T : Triangular G} (at41 : n=41) (S : Survives T)
    (actualFloor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true) : False := by
  subst n
  change 356≤G.edgeCount at actualFloor
  let A := T.a
  let q := S.index
  let W := exterior T
  let e := G.edgeCountIn W.toList
  let P := pathSet T
  let K := cliqueSet T.vertices
  let c (z : Fin 41) := (row G (K∪P) z).card
  have sh : q.val+11=T.route.length := S.actual
  have pFit : q.val+11≤ceiling A 41 := sh.symm ▸ S.length
  obtain ⟨shape,_,_,_,_,_,_⟩ := C13SmallCliqueBudget.paid T S.debits q sh (by decide) avoid
  have wEq : W.card=41-clique A-(q.val+11)-1 := by
    have sub : C13SmallCliquePhysicalCut.marked T⊆W := Finset.filter_subset _ _
    have sizes := Finset.card_sdiff_of_subset sub
    change (C13SmallCliquePhysicalCut.light T).card=W.card-(C13SmallCliquePhysicalCut.marked T).card at sizes
    have h := Finset.card_le_card sub
    change clique A+T.route.length+1+(C13SmallCliquePhysicalCut.marked T).card+
      (C13SmallCliquePhysicalCut.light T).card=41 at shape
    rw [←sh] at shape
    omega
  obtain ⟨little,big,short,wide,sparse⟩ := costs A q pFit
  rw [←wEq] at little big wide sparse
  have brief : T.route.length≤20 := by omega
  by_cases dense : C13SixLightCircumference.cap W.card<e
  · by_cases top : W.card=26
    · obtain ⟨hA,hq⟩ := wide.mp top
      have p : T.route.length=11 := by rw [←sh,hq];decide
      have cap := C13Order41Dense26.excludes T hA p top avoid noSix (by rw [←top];exact dense)
      omega
    have lower : W.card≤25 := by omega
    obtain ⟨a,b,ab,paid,marks,bound⟩ := C13SmallCliqueDenseRows.paid T q sh brief avoid noSix
      ((by decide : 22≤23).trans little) lower dense
    change a+b=W.card at ab
    have limit : e<170 := by
      have valid := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
      have lookup : ∀ w : Fin 27,C13SmallCliqueExteriorCaps.cap w.val≤169 := by decide +kernel
      have up := lookup ⟨W.card,by omega⟩
      change C13SmallCliqueExteriorCaps.cap W.card≤169 at up
      change e≤C13SmallCliqueExteriorCaps.cap W.card at valid
      omega
    have number := dense_numeric A q pFit (by rw [←wEq];exact lower) ⟨a,by omega⟩
      (by change a≤41-clique A-(q.val+11)-1;omega) ⟨e,limit⟩
      (by change C13SixLightCircumference.cap (41-clique A-(q.val+11)-1)<e;rw [←wEq];exact dense)
      (by change e≤a*(41-clique A-(q.val+11)-1-a);rw [←wEq,show W.card-a=b by omega];exact paid)
    change fixed A q+e+6*(41-clique A-(q.val+11)-1)+(clique A-3)*
      (2+2*((a*(41-clique A-(q.val+11)-1-a)-e)/2))+8 <
        356+2*((41-clique A-(q.val+11)-1)-2*((a*(41-clique A-(q.val+11)-1-a)-e)/2)) at number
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
  have cEq (z : Fin 41) : c z=(attachments G T.vertices z).card+(C13SmallCliqueEarGeometry.slots T.route z).card := by
    unfold c row
    rw [Finset.filter_union,Finset.card_union_of_disjoint (K_P.mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    exact congrArg₂ (·+·)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T z)
      ((earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount) T z)
  have oldFee (z : Fin 41) (hz : z∈W) : c z≤clique A+3 := by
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
  have casesQ : q=0 ∨ q=1 := by
    by_cases eq : q.val=0
    · exact Or.inl (Fin.ext eq)
    exact Or.inr (Fin.ext (by omega))
  have feeFirst (cls : A=1 ∨ A=2) (return11 : q=0) (z : Fin 41) (hz : z∈W) : c z≤6 := by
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
  have feeSecond (return12 : q=1) (z : Fin 41) (hz : z∈W) : c z≤7 := by
    by_cases hA : A=2
    · have p : T.route.length=12 := by rw [←sh,return12];decide
      let h : C13Order41ContactEmbedding.ModeOf T 3 := ⟨p.symm,by change C13Order41ContactModel.clique 3=clique A;rw [hA];decide⟩
      have pay := C13Order41ContactPaid.small_row h (by decide) hz avoid
      rw [C13Order41ContactPaid.contactCount] at pay
      exact Nat.le_of_lt_succ pay
    have hp := oldFee z hz
    rcases casesA with eq|eq|eq <;> (rw [eq] at hp; first | exact hp.trans (by decide) | exact hp | contradiction)
  by_cases special : A=0 ∧ q=0
  · obtain ⟨hA,hq⟩ := special
    have top : W.card=26 := wide.mpr ⟨hA,hq⟩
    have p : T.route.length=11 := by rw [←sh,hq];decide
    let h : C13Order41ContactEmbedding.ModeOf T 0 := ⟨p.symm,by change C13Order41ContactModel.clique 0=clique A;rw [hA];decide⟩
    let heavy := W.filter (fun z=>6≤c z)
    have independent (x : Fin 41) (hx : x∈heavy) (y : Fin 41) (hy : y∈heavy) :
        ¬(relation G).Adj x y := by
      obtain ⟨xW,xFull⟩ := Finset.mem_filter.mp hx
      obtain ⟨yW,yFull⟩ := Finset.mem_filter.mp hy
      exact C13Order41ContactPaid.independent_full h xW yW
        (by rw [C13Order41ContactPaid.contactCount];exact xFull)
        (by rw [C13Order41ContactPaid.contactCount];exact yFull) avoid
    have few : heavy.card≤20 := stable heavy independent
    have pay : (∑ z∈W,c z)≤5*W.card+heavy.card := by
      have charge (z : Fin 41) (hz : z∈W) : c z≤5+(if 6≤c z then 1 else 0) := by
        have hp := oldFee z hz
        rw [hA] at hp
        change c z≤6 at hp
        split <;> omega
      have up := Finset.sum_le_sum (s:=W) charge
      rw [Finset.sum_add_distrib,Finset.sum_const,←Finset.sum_filter,Finset.sum_const,
        Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,Nat.mul_comm W.card 5] at up
      exact up
    have floor : e≤157 := by
      have exact : C13SixLightCircumference.cap 26=157 := by decide +kernel
      rw [top,exact] at dense
      omega
    have fixedE : fixed A q=48 := by rw [hA,hq];decide +kernel
    omega
  have pay : (∑ z∈W,c z) ≤ (if q=0 then 6*W.card else 7*W.card) := by
    by_cases first : q=0
    · rw [ite_eq_left first]
      have cls : A=1 ∨ A=2 := casesA.elim (fun eq=>(special ⟨eq,first⟩).elim) id
      simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=W) (fun z hz=>feeFirst cls first z hz)
    rw [ite_eq_right first]
    have second := casesQ.resolve_left first
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=W) (fun z hz=>feeSecond second z hz)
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
      B∈D.decomposition.blocks ∧ 42≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,prior,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourAfterOrder40.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,noStable,noSix,shape⟩
  by_contra! short
  have eq : B.order=41 := by omega
  rcases shape with ⟨T,⟨S⟩⟩|⟨order,_⟩
  · exact cannot eq S floor noCycle noStable noSix
  omega

#print axioms reduce
end Erdos556External.C13ColourAfterOrder41

