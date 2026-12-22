module
import all C13SmallCliqueDenseRows
import all C13SmallCliqueThreeLight

/-! Christian Hissibini, private. Close order forty by separating
the dense bipartite exterior from the sparse three-light profiles. -/
namespace Erdos556External.C13ColourAfterOrder40

open C13ColourSmallCliqueReturns (Triangular)
open C13ColourSmallCliqueProfileFrontier (Survives)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueBudget (score scoreWith)
open C13SmallCliqueProfileNumbers (ceiling)
open C13SmallCliqueDenseRows (fixed)
open C13SixGoodCut (totalDefect)
open C13PartitionEdgeLedger (directed)
open C13ColourBlockFrontier (booleanView)
open C13BipartiteBlock (StableCap)
open C13ColourPentagonFrontier (Terminal)
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def width (a : Fin 3) (q : Fin 12) : Nat := 40-clique a-(q.val+11)-1

private def low (a : Fin 3) : Nat := if a=1 then 133 else 121

private theorem widths : ∀ a : Fin 3,∀ q : Fin 12,q.val+11 ≤ ceiling a 40 → 22 ≤ width a q ∧ width a q ≤ 25 := by
  decide +kernel

private def denseCheck (a : Fin 3) (q : Fin 12) : Prop :=
  let w := width a q
  ∀ s : Fin 26,s.val ≤ w → ∀ e : Fin 157,C13SixLightCircumference.cap w < e.val →
    e.val ≤ s.val*(w-s.val) →
    let debt := (s.val*(w-s.val)-e.val)/2
    fixed a q+e.val+6*w+(clique a-3)*(2+2*debt)+8 <
      C13OddRimBudget.manuscriptFloor 40+2*(w-2*debt)

private instance (a : Fin 3) (q : Fin 12) : Decidable (denseCheck a q) := by unfold denseCheck;infer_instance

private theorem highLeft : ∀ q : Fin 12,q.val+11 ≤ ceiling 0 40 → denseCheck 0 q := by decide +kernel
private theorem highMiddle : ∀ q : Fin 12,q.val+11 ≤ ceiling 1 40 → denseCheck 1 q := by decide +kernel
private theorem highRight : ∀ q : Fin 12,q.val+11 ≤ ceiling 2 40 → denseCheck 2 q := by decide +kernel

private theorem denseNumbers (a : Fin 3) (q : Fin 12) (pFit : q.val+11 ≤ ceiling a 40) : denseCheck a q := by
  fin_cases a
  · exact highLeft q pFit
  · exact highMiddle q pFit
  exact highRight q pFit

private def sparseCheck (a : Fin 3) (q : Fin 12) : Prop :=
  let w := width a q
  let cap := C13SixLightCircumference.cap w
  ∀ h : Fin 26,h.val ≤ w →
    let l := w-h.val
    C13OddRimBudget.manuscriptFloor 40 ≤ score a q h.val l 0 0 →
    C13OddRimBudget.manuscriptFloor 40 ≤ scoreWith a q h.val l 0 0 cap →
      (a=1 ∨ a=2) ∧ l=3 ∧ 20 ≤ h.val ∧
      scoreWith a q h.val l 0 0 (low a-1) < C13OddRimBudget.manuscriptFloor 40

private instance (a : Fin 3) (q : Fin 12) : Decidable (sparseCheck a q) := by unfold sparseCheck;infer_instance

private theorem lowNumbers : ∀ a : Fin 3,∀ q : Fin 12,q.val+11 ≤ ceiling a 40 → sparseCheck a q := by decide +kernel

private theorem remainingCut : ∀ a : Fin 3,∀ q : Fin 12,∀ h : Fin 26,
    q.val+11 ≤ ceiling a 40 → clique a+(q.val+11)+1+h.val+3=40 → (a=1 ∨ a=2) → 20 ≤ h.val →
    ((threshold a-1)*h.val)/2+3+h.val*3 ≤ low a+6 ∧ h.val+15+3+h.val*3 < low a := by decide +kernel

private theorem cannot {n : Nat} {G : RamseyC12.Graph n} {T : Triangular G} (at40 : n=40) (S : Survives T)
    (actualFloor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ z : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (z i) (z j)=true) : False := by
  subst n
  let A := T.a
  let q := S.index
  let H := marked T
  let L := light T
  let W := exterior T
  let h := H.card
  let l := L.card
  let e := G.edgeCountIn W.toList
  let D := S.debits
  let c := D.cut.parts
  let v := D.cut.core.right.card
  have sh : q.val+11=T.route.length := S.actual
  have pFit : q.val+11≤ceiling A 40 := sh.symm ▸ S.length
  obtain ⟨shape,hFit,_,lFit,_,sum,real⟩ := C13SmallCliqueBudget.paid T D q sh (by decide) avoid
  change clique A+T.route.length+1+h+l=40 at shape
  rw [←sh] at shape
  have hp : H⊆W := Finset.filter_subset _ _
  have lp : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hp
  have wSize : W.card=h+l := by rw [←cover,Finset.card_union_of_disjoint apart]
  have wEq : width A q=W.card := by unfold width;omega
  obtain ⟨wMin,wMax⟩ := widths A q pFit
  rw [wEq] at wMin wMax
  have floor := S.budget
  change C13OddRimBudget.manuscriptFloor 40≤score A q h l c v at floor
  have raw := S.actualBudget
  change C13OddRimBudget.manuscriptFloor 40≤scoreWith A q h l c v e at raw
  have natural : C13OddRimBudget.manuscriptFloor 40≤score A q h l 0 0 :=
    floor.trans ((Nat.le_add_right _ _).trans (C13SmallCliqueProfileNumbers.debit A q h l c v hFit lFit))
  have actual : C13OddRimBudget.manuscriptFloor 40≤scoreWith A q h l 0 0 e :=
    raw.trans (C13SmallCliqueProfileNumbers.actual_debit A q h l c v e hFit lFit)
  by_cases strict : C13SixLightCircumference.cap W.card<e
  · obtain ⟨a,b,ab,density,marks,paid⟩ := C13SmallCliqueDenseRows.paid T q sh S.short avoid noSix wMin wMax strict
    change a+b=W.card at ab
    have aFit : a<26 := by omega
    have cap := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
    have values : ∀ w : Fin 26,C13SmallCliqueExteriorCaps.cap w.val≤156 := by decide +kernel
    have top := values ⟨W.card,by omega⟩
    change C13SmallCliqueExteriorCaps.cap W.card≤156 at top
    have eFit : e<157 := by change e≤C13SmallCliqueExteriorCaps.cap W.card at cap;omega
    have bEq : width A q-a=b := by omega
    have run := denseNumbers A q pFit ⟨a,aFit⟩ (by change a≤width A q;omega) ⟨e,eFit⟩
      (by change C13SixLightCircumference.cap (width A q)<e;rw [wEq];exact strict)
      (by change e≤a*(width A q-a);rw [bEq];exact density)
    change fixed A q+e+6*width A q+(clique A-3)*(2+2*((a*(width A q-a)-e)/2))+8 <
      C13OddRimBudget.manuscriptFloor 40+2*(width A q-2*((a*(width A q-a)-e)/2)) at run
    rw [bEq,wEq] at run
    change h≤2+2*((a*b-e)/2) at marks
    have cost := Nat.mul_le_mul_left (clique A-3) marks
    change G.edgeCount+2*(W.card-2*((a*b-e)/2))≤fixed A q+e+6*W.card+(clique A-3)*h+8 at paid
    omega
  have eCap : e≤C13SixLightCircumference.cap W.card := by omega
  have sparse : C13OddRimBudget.manuscriptFloor 40≤scoreWith A q h l 0 0 (C13SixLightCircumference.cap W.card) := by
    apply actual.trans
    simp only [scoreWith]
    omega
  have hRoom : h<26 := by omega
  have lEq : width A q-h=l := by omega
  obtain ⟨mode,lSize,many,lowProfile⟩ := lowNumbers A q pFit ⟨h,hRoom⟩
    (by change h≤width A q;omega) (by change C13OddRimBudget.manuscriptFloor 40≤score A q h (width A q-h) 0 0;rw [lEq];exact natural)
    (by
      change C13OddRimBudget.manuscriptFloor 40≤scoreWith A q h (width A q-h) 0 0 (C13SixLightCircumference.cap (width A q))
      rw [lEq,wEq]
      exact sparse)
  change width A q-h=3 at lSize
  rw [lEq] at lSize
  change 20≤h at many
  change scoreWith A q h (width A q-h) 0 0 (low A-1)<C13OddRimBudget.manuscriptFloor 40 at lowProfile
  rw [lEq] at lowProfile
  have lower : low A≤e := by
    by_contra! small
    have mono : scoreWith A q h l 0 0 e≤scoreWith A q h l 0 0 (low A-1) := by
      simp only [scoreWith]
      omega
    exact (Nat.not_lt_of_ge (actual.trans mono)) lowProfile
  have split := (liveEdgeSplit%) G H L apart
  rw [cover] at split
  change e=G.edgeCountIn H.toList+G.edgeCountIn L.toList+directed G H L at split
  have lEdges := C13CliqueNineShortBudget.edges_cap G L
  change G.edgeCountIn L.toList≤(RamseyC9.edgePairs l).length at lEdges
  rw [lSize,show (RamseyC9.edgePairs 3).length=3 by decide +kernel] at lEdges
  have free : C13SmallCliqueMarkedPathBound.Free G H (threshold A) := by
    rintro x y ⟨P⟩
    have xMany := (Finset.mem_filter.mp (C13PathsOnDisjointSets.head_mem P)).2
    have ySome : 0<(C12CliqueExteriorPaths.attachments G T.vertices y).card := by
      have := (Finset.mem_filter.mp (C13PathsOnDisjointSets.tail_mem P)).2
      omega
    obtain ⟨i,j,ne,first,last⟩ := C12CliqueExteriorPaths.distinct_labels xMany ySome
    have lengths : ∀ a : Fin 3,12≤clique a+threshold a ∧ threshold a≤10 := by decide +kernel
    exact avoid (C13CliqueRestrictedEar.forbidden_length G T.vertices T.complete
      (lengths A).1 (lengths A).2
      ⟨x,y,i,j,ne,first,last,P.path,fun i=>
        (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
          (hp (P.contained i))⟩)
  have hEdges := C13SmallCliqueMarkedPathBound.paid G H (by have := A.isLt;unfold threshold C13SmallCliqueMarkedBlocks.base;omega) free
  have hBound : G.edgeCountIn H.toList≤((threshold A-1)*h)/2 := by
    change 2*G.edgeCountIn H.toList≤(threshold A-1)*h at hEdges
    omega
  obtain ⟨bill,impossible⟩ := remainingCut A q ⟨h,hRoom⟩ pFit (by change clique A+(q.val+11)+1+h+3=40;omega) mode many
  change ((threshold A-1)*h)/2+3+h*3≤low A+6 at bill
  change h+15+3+h*3<low A at impossible
  have deficit : totalDefect G H L≤6 := by
    unfold totalDefect
    change h*l-directed G H L≤6
    rw [lSize]
    omega
  have smallH := C13SmallCliqueThreeLight.paid T avoid mode many lSize deficit
  have cut : directed G H L≤h*l := by
    rw [C13CliqueTenRowLedger.directed_rows]
    have rows := Finset.sum_le_sum (s:=H) (fun x _=>
      (Finset.card_le_card (Finset.filter_subset _ _) : (C13CliqueTenRowLedger.row G L x).card≤L.card))
    simpa using rows
  change G.edgeCountIn H.toList≤h+15 at smallH
  rw [lSize] at cut
  omega

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 41≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      ((∃ T : Triangular G,Nonempty (Survives T)) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,noStable,noSix,shape⟩ :=
    C13ColourAfterOrder39.reduce colour symm avoid
  refine ⟨c,D,B,member,?_,floor,two,noCycle,noStable,noSix,shape⟩
  by_contra! short
  have edge : B.order=40 := by omega
  rcases shape with ⟨T,⟨S⟩⟩|⟨order,_⟩
  · exact cannot edge S floor noCycle noSix
  omega

#print axioms reduce
end Erdos556External.C13ColourAfterOrder40
