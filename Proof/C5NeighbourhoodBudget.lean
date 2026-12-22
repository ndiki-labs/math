module
import all C5NeighbourhoodEdges
import all C5HighDegreeBudget

/-! Christian Hissibini, private. The exterior attachment and
neighbourhood counts pay the exact reflected high-degree budget
on the real pentagon-free graph. -/
namespace Erdos556External.C5NeighbourhoodBudget

open RamseyC12 C12RimSplice C12ShortCircumference
open C5NeighbourhoodExterior C5NeighbourhoodReserve C5NeighbourhoodEdges
open C5ArrangeMatching
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem across {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    G.cutCount A.toList B.toList=∑ x∈A,(B.filter (fun y=>G.adj x y=true)).card := by
  unfold Graph.cutCount
  have tally : (∑ x∈A,G.degreeIn B.toList x)=(A.toList.map (G.degreeIn B.toList)).sum := by
    simpa using List.sum_toFinset (G.degreeIn B.toList) A.nodup_toList
  rw [←tally]
  exact Finset.sum_congr rfl (fun x _=>degree_card G B x)

private theorem partition {V : Type} [DecidableEq V] (S T : Finset V) (inside : T⊆S) :
    T∪(S\T)=S ∧ Disjoint T (S\T) ∧ T.card+(S\T).card=S.card := by
  have cover : T∪(S\T)=S := by
    ext x
    by_cases h : x∈T
    · simp [h,inside h]
    simp [h]
  have disjoint : Disjoint T (S\T) := Finset.disjoint_left.mpr (fun _ ht hs=>(Finset.mem_sdiff.mp hs).2 ht)
  exact ⟨cover,disjoint,(Finset.card_union_of_disjoint disjoint).symm.trans (congrArg Finset.card cover)⟩

abbrev exterior {n : Nat} (G : Graph n) (v : Fin n) :=
  Finset.univ \ insert v (near G v)

abbrev multiple {n : Nat} (G : Graph n) (v : Fin n) :=
  (exterior G v).filter (fun x=>2≤(row G v x).card)

abbrev twice {n : Nat} (G : Graph n) (v : Fin n) :=
  multiple G v \ largeRows G v

abbrev lowerRows {n : Nat} (G : Graph n) (v : Fin n) :=
  exterior G v \ multiple G v

abbrev zeroRows {n : Nat} (G : Graph n) (v : Fin n) :=
  (lowerRows G v).filter (fun x=>(row G v x).card=0)

abbrev singleRows {n : Nat} (G : Graph n) (v : Fin n) :=
  lowerRows G v \ zeroRows G v

theorem measured (G : Graph 17) (v : Fin 17) (avoid : ¬G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin 17),U.card=9 → ¬UniqueNeighbour (relation G) U) :
    let d := G.degree v
    let I := isolates G v
    let A := active G v
    let E := exterior G v
    let Z := zeroRows G v
    let Q := twice G v
    let T := largeRows G v
    let L := singleRows G v
    C5HighDegreeBudget.fits d Z.card I.card Q.card T.card ∧
      G.edgeCount≤C5HighDegreeBudget.cap d Z.card I.card Q.card T.card ∧
      G.edgeCount≤d+G.edgeCountIn A.toList+G.edgeCountIn E.toList+L.card+2*Q.card+I.card*T.card ∧
      G.edgeCountIn A.toList≤d-I.card ∧
      G.edgeCountIn E.toList≤(Q.card+T.card)*Z.card+
        (16-d-Q.card-T.card)*(16-d-Q.card-T.card-1)/2 ∧
      A.card=d-I.card ∧ E.card=16-d ∧ L.card=16-d-Z.card-Q.card-T.card := by
  classical
  let H := relation G
  let N := near G v
  let I := isolates G v
  let A := active G v
  let C : Finset (Fin 17) := {v}
  let B := insert v N
  let E := exterior G v
  let d := G.degree v
  have dSize : N.card=d := C12AnchorCutBudget.whole G v
  have vOut : v∉N := fun h=>H.loopless v (Finset.mem_filter.mp h).2
  have bSize : B.card=d+1 := by rw [Finset.card_insert_of_notMem vOut,dSize]
  obtain ⟨all,apart,card⟩ := partition Finset.univ B (Finset.subset_univ _)
  change B∪E=Finset.univ at all
  change Disjoint B E at apart
  change B.card+E.card=17 at card
  have eSize : E.card=16-d := by omega
  have notNear (x : Fin 17) (hx : x∈E) : v≠x ∧ ¬H.Adj v x := by
    have free := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun eq=>free (eq ▸ Finset.mem_insert_self _ _),
      fun link=>free (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,link⟩))⟩
  let M := multiple G v
  let T := largeRows G v
  let Q := twice G v
  let R := lowerRows G v
  let Z := zeroRows G v
  let L := singleRows G v
  have tSpec (x : Fin 17) : x∈T ↔ x∈E ∧ 3≤(row G v x).card := by
    have shape : E=(Finset.univ.erase v) \ N := by
      ext y
      simp [E,exterior,N,not_or]
    unfold T largeRows
    rw [←shape]
    exact Finset.mem_filter
  have inside : T⊆M := by
    intro x hx
    obtain ⟨outer,wide⟩ := (tSpec x).mp hx
    exact Finset.mem_filter.mpr ⟨outer,by omega⟩
  obtain ⟨uQT,sQT,cardQT⟩ := partition M T inside
  change T∪Q=M at uQT
  change Disjoint T Q at sQT
  obtain ⟨uMR,sMR,cardMR⟩ := partition E M (Finset.filter_subset _ _)
  change M∪R=E at uMR
  change Disjoint M R at sMR
  obtain ⟨uZL,sZL,cardZL⟩ := partition R Z (Finset.filter_subset _ _)
  change Z∪L=R at uZL
  change Disjoint Z L at sZL
  have rSize : R.card=16-d-Q.card-T.card := by
    change T.card+Q.card=M.card at cardQT
    change M.card+R.card=E.card at cardMR
    omega
  have lSize : L.card=16-d-Z.card-Q.card-T.card := by
    change Z.card+L.card=R.card at cardZL
    omega
  have iIn : I⊆N := Finset.filter_subset _ _
  obtain ⟨uIA,sIA,cardIA⟩ := partition N I iIn
  change I∪A=N at uIA
  change Disjoint I A at sIA
  change I.card+A.card=N.card at cardIA
  have aSize : A.card=d-I.card := by omega
  have noT (x : Fin 17) (hx : x∈T) : row G v x⊆I := by
    obtain ⟨outer,wide⟩ := (tSpec x).mp hx
    obtain ⟨notCentre,far⟩ := notNear x outer
    intro a ha
    have aIn : a∈N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
    refine Finset.mem_filter.mpr ⟨aIn,?_⟩
    intro y hy
    exact Bool.eq_false_of_not_eq_true
      (isolate_neighbours G v avoid far notCentre wide ha y (Finset.mem_filter.mp hy).2)
  have isolated (x : Fin 17) (hx : x∈I) (y : Fin 17) (hy : y∈N) : G.adj x y=false :=
    (Finset.mem_filter.mp hx).2 y hy
  have withinI : G.edgeCountIn I.toList=0 :=
    no_edges G I.toList (fun x hx y hy=>isolated x (Finset.mem_toList.mp hx) y (iIn (Finset.mem_toList.mp hy)))
  have acrossI : G.cutCount I.toList A.toList=0 :=
    G.cutCount_zero I.toList A.toList (fun x hx y hy=>
      isolated x (Finset.mem_toList.mp hx) y ((Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1))
  have neigh := edge_split G I A sIA
  rw [uIA,withinI,acrossI,Nat.zero_add,Nat.add_zero] at neigh
  have sub := at_most_vertices G A (C5NeighbourhoodDegree.no_three G v A (fun _ hx=>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2) avoid)
  have nCap : G.edgeCountIn N.toList≤d-I.card := by rwa [neigh,←aSize]
  have cDisjoint : Disjoint C N := Finset.disjoint_left.mpr (by simpa [C] using vOut)
  have core : C∪N=B := by simp [C,B]
  have starCount : G.cutCount C.toList N.toList=d := by
    rw [show C.toList=[v] from by simp [C]]
    change G.degreeIn N.toList v+0=d
    rw [Nat.add_zero,degree_card]
    have own : N.filter (fun x=>G.adj v x=true)=N := by
      ext x
      simp [N,near]
    rw [own,dSize]
  have oneVertex : G.edgeCountIn C.toList=0 := by simp [C,Graph.edgeCountIn,Graph.degreeIn]
  have internal := edge_split G C N cDisjoint
  rw [core,oneVertex,starCount,Nat.zero_add] at internal
  have bCap : G.edgeCountIn B.toList≤d+(d-I.card) := by omega
  have outsideNoEdge (x : Fin 17) (hx : x∈M) (y : Fin 17) (hy : y∈E) :
      (row G v y).Nonempty → ¬H.Adj x y := by
    obtain ⟨belongs,many⟩ := Finset.mem_filter.mp hx
    obtain ⟨notX,outX⟩ := notNear x belongs
    obtain ⟨notY,outY⟩ := notNear y hy
    exact no_edge G v avoid outX outY notX notY many
  have mZero : G.edgeCountIn M.toList=0 := by
    apply no_edges
    intro x hx y hy
    obtain ⟨outer,wide⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hy)
    exact Bool.eq_false_of_not_eq_true (outsideNoEdge x (Finset.mem_toList.mp hx) y outer
      (Finset.card_pos.mp (by omega)))
  have intoZ (x : Fin 17) (hx : x∈M) : R.filter (fun y=>G.adj x y=true)⊆Z := by
    intro y hy
    obtain ⟨yr,yEdge⟩ := Finset.mem_filter.mp hy
    have yE := (Finset.mem_sdiff.mp yr).1
    refine Finset.mem_filter.mpr ⟨yr,?_⟩
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
      (fun good=>outsideNoEdge x hx y yE good yEdge))
  have boundCross : G.cutCount M.toList R.toList≤M.card*Z.card := by
    rw [across]
    simpa [Finset.sum_const,Nat.nsmul_eq_mul] using Finset.sum_le_sum (s:=M)
      (fun x hx=>Finset.card_le_card (intoZ x hx))
  have eCount := edge_split G M R sMR
  rw [uMR,mZero,Nat.zero_add] at eCount
  have rCount := G.edgeCountIn_le_pairBudget R.toList
  rw [Finset.length_toList,pairBudget_eq] at rCount
  have eCap : G.edgeCountIn E.toList≤(Q.card+T.card)*Z.card+R.card*(R.card-1)/2 := by
    change T.card+Q.card=M.card at cardQT
    rw [←cardQT,Nat.add_comm T.card Q.card] at boundCross
    omega
  have attachment (x : Fin 17) (hx : x∈E) : B.filter (fun y=>G.adj x y=true)=row G v x := by
    have noV : G.adj x v≠true := fun link=>(notNear x hx).2 (H.symmetric link)
    ext y
    by_cases atV : y=v
    · subst y
      simp [B,row,noV]
    simp [B,N,near,row,atV,and_assoc]
  have cutE : G.cutCount E.toList B.toList=∑ x∈E,(row G v x).card := by
    rw [across]
    exact Finset.sum_congr rfl (fun x hx=>congrArg Finset.card (attachment x hx))
  have lBill : (∑ x∈L,(row G v x).card)≤L.card := by
    have term (x : Fin 17) (hx : x∈L) : (row G v x).card≤1 := by
      obtain ⟨inR,_⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨inE,notM⟩ := Finset.mem_sdiff.mp inR
      by_contra! many
      exact notM (Finset.mem_filter.mpr ⟨inE,by omega⟩)
    simpa using Finset.sum_le_sum (s:=L) term
  have zBill : (∑ x∈Z,(row G v x).card)=0 :=
    Finset.sum_eq_zero (fun _ hx=>(Finset.mem_filter.mp hx).2)
  have qBill : (∑ x∈Q,(row G v x).card)≤2*Q.card := by
    have term (x : Fin 17) (hx : x∈Q) : (row G v x).card≤2 := by
      obtain ⟨inM,notT⟩ := Finset.mem_sdiff.mp hx
      by_contra! many
      exact notT ((tSpec x).mpr ⟨(Finset.mem_filter.mp inM).1,by omega⟩)
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=Q) term
  have tBill : (∑ x∈T,(row G v x).card)≤I.card*T.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=T)
      (fun x hx=>Finset.card_le_card (noT x hx))
  have tally : (∑ x∈E,(row G v x).card)=
      (∑ x∈T,(row G v x).card)+(∑ x∈Q,(row G v x).card)+(∑ x∈L,(row G v x).card) := by
    rw [←uMR,Finset.sum_union sMR,←uQT,Finset.sum_union sQT,←uZL,Finset.sum_union sZL,zBill,Nat.zero_add]
  rw [tally] at cutE
  have limits := C5NeighbourhoodReserve.limits G v avoid noMatching
  change 2*d+I.card≤24 ∧ 2*(d-I.card)+3*T.card≤24 ∧ (T.card=0 ∨ 3≤I.card) at limits
  have iSize : I.card≤d := by omega
  have space : Z.card+Q.card+T.card≤16-d := by
    change T.card+Q.card=M.card at cardQT
    change M.card+R.card=E.card at cardMR
    change Z.card+L.card=R.card at cardZL
    omega
  have whole := edge_split G E B apart.symm
  have order : (Finset.univ : Finset (Fin 17)).toList.Perm (List.finRange 17) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
    intro x
    simp
  have countWhole := (G.edgeCountIn_perm order).trans (G.edgeCountIn_finRange)
  rw [Finset.union_comm E B,all,countWhole] at whole
  rw [neigh] at internal
  have total : G.edgeCount≤d+G.edgeCountIn A.toList+G.edgeCountIn E.toList+L.card+2*Q.card+I.card*T.card := by
    omega
  have aCap : G.edgeCountIn A.toList≤d-I.card := by omega
  rw [rSize] at eCap
  have ceiling : G.edgeCount≤C5HighDegreeBudget.cap d Z.card I.card Q.card T.card := by
    change G.edgeCount≤d+(d-I.card)+(Q.card+T.card)*Z.card+
        (16-d-Q.card-T.card)*(16-d-Q.card-T.card-1)/2+
        (16-d-Z.card-Q.card-T.card)+2*Q.card+I.card*T.card
    rw [lSize] at total
    omega
  exact ⟨⟨iSize,space,limits.1,limits.2.1,limits.2.2⟩,ceiling,total,aCap,eCap,aSize,eSize,lSize⟩

theorem excludes_high_degree (G : Graph 17) (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17),U.card=9 → ¬UniqueNeighbour (relation G) U) :
    ∀ v,G.degree v≤9 := by
  intro v
  by_contra! high
  have below : G.degree v≤12 := C5NeighbourhoodDegree.cap G avoid noMatching v
  obtain ⟨fits,edgeBound,_⟩ := measured G v avoid noMatching
  have impossible := C5HighDegreeBudget.strict _ _ _ _ _ (by omega) below fits
  exact (Nat.not_lt_of_ge (dense.trans edgeBound)) impossible

set_option pp.fullNames true in
#check @excludes_high_degree
#print axioms measured
#print axioms excludes_high_degree

end Erdos556External.C5NeighbourhoodBudget
