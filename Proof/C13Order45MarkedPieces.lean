module
import all C13Order45EightPaths

/-! Christian Hissibini, private. Use the deficit below three edges per
vertex to recover the three marked pieces without enumerating graphs. -/
namespace Erdos556External.C13Order45MarkedPieces

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open C13SmallCliqueMarkedPathBound (Free)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light)
open C12CliqueExteriorPaths (attachments distinct_labels)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem cap (s : Fin 9) : SimpleGraph.turanNumber s.val 4≤3*s.val := by
  rw [SimpleGraph.turanNumber_eq]
  have all : ∀ s : Fin 9,
      (s.val^2-(s.val%4)^2)*(4-1)/(2*4)+(s.val%4).choose 2≤3*s.val := by decide +kernel
  exact all s

private theorem lowCap : ∀ s : Fin 9,4≤s.val→s.val≤6→
    SimpleGraph.turanNumber s.val 4+4≤3*s.val := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

private theorem atSeven : SimpleGraph.turanNumber 7 4=18 := by rw [SimpleGraph.turanNumber_eq];decide
private theorem atEight : SimpleGraph.turanNumber 8 4=24 := by rw [SimpleGraph.turanNumber_eq];decide

private theorem subFree {n : Nat} {G : Graph n} {A B : Finset (Fin n)}
    (sub : A⊆B) (free : Free G B 8) : Free G A 8 := by
  rintro a b ⟨P⟩
  exact free a b ⟨⟨P.path,fun i=>sub (P.contained i)⟩⟩

private theorem split {n : Nat} (G : Graph n) {A S : Finset (Fin n)} (sub : A⊆S)
    (closed : ∀ u∈A,∀ v∈S\A,¬(relation G).Adj u v) :
    G.edgeCountIn S.toList=G.edgeCountIn A.toList+G.edgeCountIn (S\A).toList := by
  classical
  have dis : Disjoint A (S\A) := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have proof := (liveEdgeSplit%) G A (S\A) dis
  have zero : directed G A (S\A)=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    exact ite_eq_right (closed u hu v hv)
  rwa [Finset.union_sdiff_of_subset sub,zero,Nat.add_zero] at proof

private theorem upper {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (absent : ¬∃ K : Fin 5 ↪ Fin n,∀ i j,i≠j→G.adj (K i) (K j)=true)
    (free : Free G S 8) : G.edgeCountIn S.toList≤3*S.card := by
  classical
  revert free
  refine Finset.strongInductionOn (p:=fun S=>Free G S 8→G.edgeCountIn S.toList≤3*S.card) S ?_
  intro S ih free
  by_cases zero : S=∅
  · simp [zero,Graph.edgeCountIn]
  by_cases sparse : ∃ x∈S,(row G S x).card≤3
  · obtain ⟨x,hx,deg⟩ := sparse
    have bill := (lowerDelete%) G S hx
    have prior := ih (S.erase x) (Finset.erase_ssubset hx) (subFree (Finset.erase_subset _ _) free)
    have sizes := Finset.card_erase_add_one hx
    omega
  push Not at sparse
  obtain ⟨A,sub,positive,small,closed⟩ :=
    (priorTuran% C13SmallCliqueMarkedPathBound Erdos556External.C13SmallCliqueMarkedPathBound.component)
      G S (Finset.nonempty_iff_ne_empty.mpr zero) (by decide : 1≤8) free (fun x hx=>by
        have rd := sparse x hx
        omega)
  have bill := split G sub closed
  have aCap := C13Order45TuranReturn.inducedCap (r:=4) G A absent
  have aEdges : G.edgeCountIn A.toList≤3*A.card := aCap.trans (cap ⟨A.card,by omega⟩)
  have sizes := Finset.card_sdiff_of_subset sub
  have full := Finset.card_le_card sub
  have smaller : S\A⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,by
    intro eq
    rw [eq] at sizes
    have := Finset.card_le_card sub
    omega⟩
  have prior := ih (S\A) smaller (subFree Finset.sdiff_subset free)
  omega

private structure Piece {n : Nat} (G : Graph n) (S : Finset (Fin n)) where
  carrier : Finset (Fin n)
  within : carrier⊆S
  size : carrier.card=8
  rich : 21≤G.edgeCountIn carrier.toList
  closed : ∀ u∈carrier,∀ v∈S\carrier,¬(relation G).Adj u v

private theorem pieceOrShort {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (absent : ¬∃ K : Fin 5 ↪ Fin n,∀ i j,i≠j→G.adj (K i) (K j)=true)
    (free : Free G S 8) (many : 3*S.card≤G.edgeCountIn S.toList+3) :
    Nonempty (Piece G S) ∨ S.card=0 ∨ S.card=1 ∨ S.card=7 := by
  classical
  revert free many
  refine Finset.strongInductionOn (p:=fun S=>Free G S 8→3*S.card≤G.edgeCountIn S.toList+3 →
    Nonempty (Piece G S) ∨ S.card=0 ∨ S.card=1 ∨ S.card=7) S ?_
  intro S ih free many
  by_cases zero : S=∅
  · exact Or.inr (Or.inl (by simp [zero]))
  by_cases sparse : ∃ x∈S,(row G S x).card≤3
  · obtain ⟨x,hx,deg⟩ := sparse
    let D := S.erase x
    have sub : D⊆S := Finset.erase_subset _ _
    have size : D.card+1=S.card := Finset.card_erase_add_one hx
    have bill := (lowerDelete%) G S hx
    change G.edgeCountIn S.toList=G.edgeCountIn D.toList+(row G S x).card at bill
    rcases ih D (Finset.erase_ssubset hx) (subFree sub free) (by omega) with proof|empty|one|seven
    · obtain ⟨P⟩ := proof
      refine Or.inl ⟨⟨P.carrier,P.within.trans sub,P.size,P.rich,?_⟩⟩
      intro u hu v hv edge
      obtain ⟨vS,vAway⟩ := Finset.mem_sdiff.mp hv
      by_cases eq : v=x
      · subst v
        obtain ⟨w,⟨Route⟩⟩ := C13Order45EightPaths.prescribed G P.carrier P.size absent P.rich hu
        let reverse : On (relation G) 7 w u (↑S : Set (Fin n)) :=
          ⟨Route.path.reverse,fun i=>sub (P.within (Route.contained (Fin.rev i)))⟩
        have off (i : Fin 8) : reverse.path.vertex i≠x := by
          intro meet
          have h : reverse.path.vertex i∈D := P.within (Route.contained (Fin.rev i))
          exact (Finset.notMem_erase _ _) (meet ▸ h)
        let longer := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.onSet)
          S reverse off hx edge
        exact free w x ⟨longer⟩
      exact P.closed u hu v (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨eq,vS⟩,vAway⟩) edge
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · have s2 : S.card=2 := by omega
      have up := C13Order45TuranReturn.inducedCap (r:=4) G S absent
      rw [s2,show SimpleGraph.turanNumber 2 4=1 by rw [SimpleGraph.turanNumber_eq];decide] at up
      omega
    have s8 : S.card=8 := by omega
    exact Or.inl ⟨⟨S,(fun _=>id),s8,(by omega),fun _ _ _ hv=>((Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hv).1).elim⟩⟩
  push Not at sparse
  obtain ⟨A,sub,positive,small,closed⟩ :=
    (priorTuran% C13SmallCliqueMarkedPathBound Erdos556External.C13SmallCliqueMarkedPathBound.component)
      G S (Finset.nonempty_iff_ne_empty.mpr zero) (by decide : 1≤8) free (fun x hx=>by
        have rd := sparse x hx
        omega)
  let D := S\A
  have sizes : D.card=S.card-A.card := Finset.card_sdiff_of_subset sub
  have full := Finset.card_le_card sub
  have previous := upper G D absent (subFree Finset.sdiff_subset free)
  have bill := split G sub closed
  have aCap := C13Order45TuranReturn.inducedCap (r:=4) G A absent
  have atLeast : 4≤A.card := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    have room : row G S x⊆A := by
      intro y hy
      obtain ⟨yS,edge⟩ := Finset.mem_filter.mp hy
      by_contra yAway
      exact closed x hx y (Finset.mem_sdiff.mpr ⟨yS,yAway⟩) edge
    exact (show 4≤(row G S x).card from sparse x (sub hx)).trans (Finset.card_le_card room)
  have disjunction : A.card=7 ∨ A.card=8 := by
    by_contra! smallA
    have gap := lowCap ⟨A.card,by omega⟩ atLeast (by change A.card≤6;omega)
    change SimpleGraph.turanNumber A.card 4+4≤3*A.card at gap
    change G.edgeCountIn S.toList=G.edgeCountIn A.toList+G.edgeCountIn D.toList at bill
    omega
  change G.edgeCountIn S.toList=G.edgeCountIn A.toList+G.edgeCountIn D.toList at bill
  rcases disjunction with seven|eight
  · rw [seven,atSeven] at aCap
    have fullD : 3*D.card≤G.edgeCountIn D.toList := by omega
    have smaller : D⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,by
      intro eq
      rw [eq] at sizes
      omega⟩
    rcases ih D smaller (subFree Finset.sdiff_subset free) (by omega) with proof|empty|one|sevenD
    · obtain ⟨P⟩ := proof
      refine Or.inl ⟨⟨P.carrier,P.within.trans Finset.sdiff_subset,P.size,P.rich,?_⟩⟩
      intro u hu v hv edge
      obtain ⟨vS,vAway⟩ := Finset.mem_sdiff.mp hv
      by_cases atA : v∈A
      · exact closed v atA u (P.within hu) ((relation G).symmetric edge)
      exact P.closed u hu v (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨vS,atA⟩,vAway⟩) edge
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · have smallD := C13Order45TuranReturn.inducedCap (r:=4) G D absent
      rw [one,show SimpleGraph.turanNumber 1 4=0 by rw [SimpleGraph.turanNumber_eq];decide] at smallD
      omega
    have smallD := C13Order45TuranReturn.inducedCap (r:=4) G D absent
    rw [sevenD,atSeven] at smallD
    omega
  exact Or.inl ⟨⟨A,sub,eight,(by omega),closed⟩⟩

theorem lastFourClique {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (avoid : ¬G.ContainsCycle 13) (size : (marked T).card=24) (lightSize : (light T).card=5)
    (dense : 69≤G.edgeCountIn (marked T).toList) : directed G (marked T) (light T)≤40 := by
  classical
  let M := marked T
  have fourVertices : C13SmallCliqueMarkedBlocks.clique T.a=4 := by rw [four];decide
  have absent := T.maximal
  rw [fourVertices] at absent
  have free : Free G M 8 := by
    rintro x y ⟨P⟩
    have xM := head_mem P
    have yM := tail_mem P
    have xMany : 2≤(attachments G T.vertices x).card := (Finset.mem_filter.mp xM).2
    have yMany : 0<(attachments G T.vertices y).card := by
      have t : 2≤(attachments G T.vertices y).card := (Finset.mem_filter.mp yM).2
      omega
    obtain ⟨u,v,labels,first,last⟩ := distinct_labels xMany yMany
    apply avoid
    apply C13CliqueRestrictedEar.forbidden_length G T.vertices T.complete (p:=8) (by omega) (by decide)
    refine ⟨x,y,u,v,labels,first,last,P.path,?_⟩
    intro i
    exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
      (Finset.mem_filter.mp (P.contained i)).1
  have find (S : Finset (Fin n)) (within : S⊆M) (width : 8≤S.card) (many : 3*S.card≤G.edgeCountIn S.toList+3) :
      Nonempty (Piece G S) := by
    rcases pieceOrShort G S absent (subFree within free) many with proof|zero|one|seven
    · exact proof
    · omega
    · omega
    omega
  have a M' (p : Piece G M') : G.edgeCountIn p.carrier.toList≤24 := by
    have bound := C13Order45TuranReturn.inducedCap (r:=4) G p.carrier absent
    rwa [p.size,atEight] at bound
  obtain ⟨A⟩ := find M (fun _=>id) (by change 8≤(marked T).card;omega)
    (by change 3*(marked T).card≤G.edgeCountIn (marked T).toList+3;omega)
  let R := M\A.carrier
  have rSize : R.card=16 := by
    rw [show R=M\A.carrier from rfl,Finset.card_sdiff_of_subset A.within,A.size,size]
  have cA := a M A
  have bA := split G A.within A.closed
  change G.edgeCountIn (marked T).toList=G.edgeCountIn A.carrier.toList+G.edgeCountIn R.toList at bA
  obtain ⟨B⟩ := find R Finset.sdiff_subset (by omega) (by omega)
  let D := R\B.carrier
  have dSize : D.card=8 := by rw [show D=R\B.carrier from rfl,Finset.card_sdiff_of_subset B.within,B.size,rSize]
  have cB := a R B
  have bB := split G B.within B.closed
  change G.edgeCountIn R.toList=G.edgeCountIn B.carrier.toList+G.edgeCountIn D.toList at bB
  have dRich : 21≤G.edgeCountIn D.toList := by omega
  let C : Fin 3→Finset (Fin n) := ![A.carrier,B.carrier,D]
  have disAB : Disjoint A.carrier B.carrier :=
    Finset.disjoint_left.mpr (fun z az bz=>(Finset.mem_sdiff.mp (B.within bz)).2 az)
  have disAD : Disjoint A.carrier D :=
    Finset.disjoint_left.mpr (fun z az dz=>(Finset.mem_sdiff.mp (Finset.sdiff_subset dz : z∈R)).2 az)
  have disBD : Disjoint B.carrier D :=
    Finset.disjoint_left.mpr (fun z bz dz=>(Finset.mem_sdiff.mp dz).2 bz)
  apply C13Order45ThreeMarkedCuts.cut T four avoid C ?_ ?_ ?_ ?_ ?_ lightSize
  · intro v hv
    by_cases inA : v∈A.carrier
    · exact ⟨0,inA⟩
    by_cases inB : v∈B.carrier
    · exact ⟨1,inB⟩
    exact ⟨2,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv,inA⟩,inB⟩⟩
  · intro i
    fin_cases i
    · exact A.within
    · exact B.within.trans Finset.sdiff_subset
    exact Finset.sdiff_subset.trans Finset.sdiff_subset
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact (ne rfl).elim | exact disAB | exact disAB.symm |
        exact disAD | exact disAD.symm | exact disBD | exact disBD.symm
  · intro i
    fin_cases i
    · exact A.size
    · exact B.size
    exact dSize
  · intro i
    fin_cases i
    · exact A.rich
    · exact B.rich
    exact dRich

#print axioms pieceOrShort
#print axioms lastFourClique
end Erdos556External.C13Order45MarkedPieces
