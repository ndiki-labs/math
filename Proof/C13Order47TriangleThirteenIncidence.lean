module
import all C13Order46TriangleThirteenIncidence
import all C13Order47TriangleThirteenProfiles

/-! Christian Hissibini, private. When a row with six contacts has an
exterior neighbour, that neighbour has exactly one high-row neighbour. -/
namespace Erdos556External.C13Order47TriangleThirteenIncidence

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13Order44CrownEmbedding (ModeOf embedding)
open C13Order44CrownPaid (support)
open C13Order44CrownModel (connects)
open C13Order45CrownLight (candidates realizedRow)
open C13Order49AnchorWindows (contacts contact_iff)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open C13SmallCliqueExteriorCaps (cap paid)
open C13Order46TriangleThirteenIncidence (noTwo high six)
open C13Order47TriangleThirteenProfiles (allowance)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem charge {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 2)
    (width : (exterior T).card=30) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn (exterior T).toList≤allowance (high v).card (six v).card := by
  classical
  let W := exterior T
  let H := high v
  let Z := six v
  let E := W \ H
  let R := W \ Z
  let U := E.filter (fun z=>(row G Z z).Nonempty)
  let Y := H \ Z
  let e := G.edgeCountIn W.toList
  have zH : Z⊆H := Finset.filter_subset _ _
  have hL : H⊆light T := Finset.filter_subset _ _
  have hW : H⊆W := hL.trans Finset.sdiff_subset
  have zW := zH.trans hW
  have coverH : H∪E=W := Finset.union_sdiff_of_subset hW
  have coverZ : Z∪R=W := Finset.union_sdiff_of_subset zW
  have disH : Disjoint H E := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have disZ : Disjoint Z R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have coverY : Z∪Y=H := Finset.union_sdiff_of_subset zH
  have disY : Disjoint Z Y := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have subU : U⊆E := Finset.filter_subset _ _
  have fitU := Finset.card_le_card subU
  have countE : E.card=30-H.card := by
    rw [show E.card=W.card-H.card from Finset.card_sdiff_of_subset hW,width]
  have countR : R.card=30-Z.card := by
    rw [show R.card=W.card-Z.card from Finset.card_sdiff_of_subset zW,width]
  have countY : Y.card=H.card-Z.card := Finset.card_sdiff_of_subset zH
  have stable (S : Finset (Fin n)) (sub : S⊆H) : G.edgeCountIn S.toList=0 := by
    have links : directed G S S=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      obtain ⟨atX,fx⟩ := Finset.mem_filter.mp (sub hx)
      obtain ⟨atY,fy⟩ := Finset.mem_filter.mp (sub hy)
      exact ite_eq_right (C13Order45TriangleThirteenMotif.noFiveEdge v avoid atX atY fx fy)
    rw [diagonal] at links
    omega
  have single {x : Fin n} (hx : x∈E) (inU : x∈U) : (row G H x).card≤1 := by
    obtain ⟨_,z,zRow⟩ := Finset.mem_filter.mp inU
    obtain ⟨zZ,zEdge⟩ := Finset.mem_filter.mp zRow
    obtain ⟨zH',zBig⟩ := Finset.mem_filter.mp zZ
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have eq (y : Fin n) (hy : y∈row G H x) : y=z := by
      obtain ⟨yH,yEdge⟩ := Finset.mem_filter.mp hy
      obtain ⟨yL,yBig⟩ := Finset.mem_filter.mp yH
      by_contra ne
      let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
        W (zW zZ) (Finset.sdiff_subset hx) (hW yH) (Ne.symm ne)
        ((relation G).symmetric zEdge) yEdge
      exact noTwo v avoid (hL zH') yL zBig yBig P
    exact (eq a ha).trans (eq b hb).symm
  have zCut : directed G Z E≤U.card := by
    rw [symmetric G Z E,directed_rows]
    have rowBound (x : Fin n) (hx : x∈E) : (row G Z x).card≤(if x∈U then 1 else 0) := by
      split
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ zH)).trans (single hx (by assumption))
      rename_i none
      by_contra! pos
      exact none (Finset.mem_filter.mpr ⟨hx,Finset.card_pos.mp pos⟩)
    have sum := Finset.sum_le_sum rowBound
    have eq : E.filter (·∈U)=U := by
      ext x
      exact ⟨fun hx=>(Finset.mem_filter.mp hx).2,fun hx=>Finset.mem_filter.mpr ⟨subU hx,hx⟩⟩
    rwa [←Finset.sum_filter,eq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have zSame : directed G Z Y=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨atX,fx⟩ := Finset.mem_filter.mp (zH hx)
    obtain ⟨atY,fy⟩ := Finset.mem_filter.mp (Finset.sdiff_subset hy)
    exact ite_eq_right (C13Order45TriangleThirteenMotif.noFiveEdge v avoid atX atY fx fy)
  have yCut : directed G Y E≤Y.card*(E.card-U.card) := by
    rw [symmetric G Y E,directed_rows]
    have rowBound (x : Fin n) (hx : x∈E) : (row G Y x).card≤(if x∈U then 0 else Y.card) := by
      split
      · rename_i hit
        by_contra! pos
        obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
        obtain ⟨_,b,hb⟩ := Finset.mem_filter.mp hit
        have subH : row G Y x⊆row G H x := Finset.filter_subset_filter _ Finset.sdiff_subset
        have subZ : row G Z x⊆row G H x := Finset.filter_subset_filter _ zH
        have eq := Finset.card_le_one.mp (single hx hit) a (subH ha) b (subZ hb)
        subst a
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2 (Finset.mem_of_mem_filter _ hb)
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum rowBound
    have eq : E.filter (fun x=>x∉U)=E\U := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_sdiff]
    have sum : (∑ x∈E,(row G Y x).card)≤∑ x∈E,(if x∉U then Y.card else 0) := by
      simpa only [ite_not] using sum
    rw [←Finset.sum_filter,eq,Finset.sum_const,Nat.nsmul_eq_mul,
      Finset.card_sdiff_of_subset subU,Nat.mul_comm] at sum
    exact sum
  have rest : R=Y∪E := by
    show W\Z=H\Z∪E
    rw [←coverH,Finset.union_sdiff_distrib]
    have eq : E\Z=E := by
      ext i
      exact ⟨fun h=>Finset.sdiff_subset h,fun hi=>Finset.mem_sdiff.mpr
        ⟨hi,fun hz=>Finset.disjoint_left.mp disH (zH hz) hi⟩⟩
    rw [eq]
  have yE : Disjoint Y E := disH.mono Finset.sdiff_subset (fun _ hx=>hx)
  have zAll : directed G Z R≤U.card := by
    rw [rest,symmetric G Z (Y∪E),directed_rows,Finset.sum_union yE,
      ←directed_rows,←directed_rows,symmetric G Y Z,symmetric G E Z,zSame,Nat.zero_add]
    exact zCut
  have hAll : directed G H E≤U.card+Y.card*(E.card-U.card) := by
    rw [←coverY,directed_rows,Finset.sum_union disY,←directed_rows,←directed_rows]
    exact Nat.add_le_add zCut yCut
  have splitZ := (liveEdgeSplit%) G Z R disZ
  rw [coverZ,stable Z zH,Nat.zero_add] at splitZ
  have splitH := (liveEdgeSplit%) G H E disH
  rw [coverH,stable H (fun _ hx=>hx),Nat.zero_add] at splitH
  have capR := paid G R (by omega) avoid
  have capE := paid G E (by omega) avoid
  have one : e≤cap R.card+U.card := by
    change G.edgeCountIn W.toList≤_
    rw [splitZ]
    exact Nat.add_le_add capR zAll
  have two : e≤cap E.card+U.card+Y.card*(E.card-U.card) := by
    change G.edgeCountIn W.toList≤_
    rw [splitH,Nat.add_assoc]
    exact Nat.add_le_add capE hAll
  have estimate := (priorTuran% C13Order46TriangleThirteenIncidence Erdos556External.C13Order46TriangleThirteenIncidence.mixedArithmetic) fitU one two
  rw [countR,countE,countY] at estimate
  exact estimate

#print axioms charge
end Erdos556External.C13Order47TriangleThirteenIncidence
