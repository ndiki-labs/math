module
import all C13Order47LongLightCharge

namespace Erdos556External.C13Order47FiveFifteenLight

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueExteriorCaps (cap paid)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13CliqueRestrictedEar
open C13SmallCliqueEarGeometry (witnessed separated)
open C13SmallCliqueMarkedBlocks (threshold)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

set_option maxRecDepth 32768

private def compatible (i j : Nat) : Prop :=
  i<j → j-i≠11 ∧ ¬(i+3≤j ∧ j-i≤15+2-threshold ((2 : Fin 3)))

private instance (i j : Nat) : Decidable (compatible i j) := by
  unfold compatible
  infer_instance

private def rows : Finset (Finset Nat) :=
  ((Finset.range (15+1)).powersetCard 5).filter
    (fun A=>∀ i∈A,∀ j∈A,compatible i j)

private def witnesses (i j : Nat) (r : Fin 5) : Prop :=
  i≠j ∧ 0<r.val ∧ r.val<clique ((2 : Fin 3)) ∧
    (15-C13Order45ChordRoutes.distance i j)+2+r.val+2+2=13

private instance (i j : Nat) (r : Fin 5) : Decidable (witnesses i j r) := by
  unfold witnesses
  infer_instance

private theorem table : ∀ A∈rows,∀ B∈rows,∃ i∈A,∃ j∈B,∃ r : Fin 5,witnesses i j r := by
  decide +kernel

private theorem belongs {n : Nat} {G : Graph n} (T : Triangular G)
    (length : T.route.length=15) (tag : T.a=2) (avoid : ¬G.ContainsCycle 13)
    {z : Fin n} (hz : z∈exterior T) {S : Finset Nat} (sub : S⊆slots T.route z) (size : S.card=5) :
    S∈rows := by
  classical
  have along : S⊆Finset.range (15+1) := by
    intro i hi
    obtain ⟨j,rfl,_⟩ := (witnessed T.route z i).mp (sub hi)
    exact Finset.mem_range.mpr (by have := j.isLt;omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨along,size⟩,?_⟩
  intro i hi j hj less
  refine ⟨(priorTuran% C13Order47LongContactPaths Erdos556External.C13Order47LongContactPaths.closeLine) T avoid hz (sub hi) (sub hj),?_⟩
  rintro ⟨gap,short⟩
  have outC := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz
  have outP := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz
  have bound := separated T.route outC outP (sub hi) (sub hj) gap
  have tagEq := congrArg threshold tag
  omega

theorem noReturn {n : Nat} {G : Graph n} (T : Triangular G)
    (length : T.route.length=15) (tag : T.a=2) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (xSlots : 5≤(slots T.route x).card) (ySlots : 5≤(slots T.route y).card)
    (P : On (relation G) (2) x y (↑(exterior T) : Set (Fin n))) : False := by
  obtain ⟨A,subA,szA⟩ := Finset.exists_subset_card_eq xSlots
  obtain ⟨B,subB,szB⟩ := Finset.exists_subset_card_eq ySlots
  obtain ⟨i,hi,j,hj,r,ne,pos,room,total⟩ :=
    table A (belongs T length tag avoid hx subA szA) B (belongs T length tag avoid hy subB szB)
  obtain ⟨i,rfl,linkA⟩ := (witnessed T.route x i).mp (subA hi)
  obtain ⟨j,rfl,linkB⟩ := (witnessed T.route y j).mp (subB hj)
  obtain ⟨Q⟩ := (priorTuran% C13Order47LongContactPaths Erdos556External.C13Order47LongContactPaths.detour) T i j ne pos (tag.symm ▸ room)
  have apart : Disjoint (Set.range T.route.route.path.vertex∪Set.range T.vertices)
      (↑(exterior T) : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro z inside hz
    rcases inside with atLine|atCrown
    · exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz atLine
    exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz atCrown
  let reverse : On (relation G) (2) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun k=>P.contained (Fin.rev k)⟩
  have size : ((T.route.length-C13Order45ChordRoutes.distance i.val j.val)+2+r.val)+1+2+1=13 := by
    omega
  exact avoid (size ▸ closes G (connect Q reverse apart ((relation G).symmetric linkB)) linkA)

theorem paid {n : Nat} {G : Graph n} (T : Triangular G)
    (length : T.route.length=15) (tag : T.a=(2 : Fin 3)) (avoid : ¬G.ContainsCycle 13)
    (width : (exterior T).card≤34) :
    let W := exterior T
    let L := light T
    let H := C13Order47LongLightCharge.high T
    let R := L \ H
    (∑ z∈L,((C12CliqueExteriorPaths.attachments G T.vertices z).card+(slots T.route z).card))≤
      5*L.card+H.card ∧
      G.edgeCountIn L.toList≤H.card/2+H.card*R.card+
        SimpleGraph.turanNumber R.card (clique T.a) ∧
      G.edgeCountIn W.toList≤cap (W.card-H.card)+(W.card-H.card)+H.card/2 := by
  classical
  intro W L H R
  let f (z : Fin n) := (C12CliqueExteriorPaths.attachments G T.vertices z).card+(slots T.route z).card
  have lSub : L⊆W := Finset.sdiff_subset
  have hSub : H⊆L := Finset.filter_subset _ _
  have sub := hSub.trans lSub
  have apart : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have brief : T.route.length≤22 := by omega
  have bound (z : Fin n) (hz : z∈L) : f z≤5+(if z∈H then 1 else 0) := by
    have out : z∈W := lSub hz
    have one : (C12CliqueExteriorPaths.attachments G T.vertices z).card≤1 := by
      by_contra! many
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨out,many⟩)
    have anySlot := C13SmallCliqueRowBounds.any T brief out
    have fmax : f z≤6 := by
      by_cases pos : 0<(C12CliqueExteriorPaths.attachments G T.vertices z).card
      · have attachSlot := C13SmallCliqueRowBounds.attached_row T brief out pos
        unfold f
        omega
      unfold f
      omega
    by_cases rich : z∈H
    · simpa only [rich,ite_true] using fmax
    have slotSmall : (slots T.route z).card≤4 := by
      by_contra! five
      exact rich (Finset.mem_filter.mpr ⟨hz,five⟩)
    simp only [rich,ite_false,Nat.add_zero,f]
    omega
  have fees := Finset.sum_le_sum bound
  have filterEq : L.filter (·∈H)=H := by
    ext z
    exact ⟨fun m=>(Finset.mem_filter.mp m).2,fun m=>Finset.mem_filter.mpr ⟨hSub m,m⟩⟩
  have feeTotal : (∑ i∈L, (5+(if i∈H then 1 else 0)))=5*L.card+H.card := by
    rw [Finset.sum_add_distrib,←Finset.sum_filter,filterEq,Finset.sum_const,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,Nat.mul_comm L.card 5]
  rw [feeTotal] at fees
  have free : C13SmallCliqueMarkedPathBound.Free G H 2 := by
    rintro x y ⟨P⟩
    have hx : x∈H := head_mem P
    have hy : y∈H := tail_mem P
    exact noReturn T length tag avoid (sub hx) (sub hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      ⟨P.path,fun k=>sub (P.contained k)⟩
  have qPos : 1≤2 := by decide
  have hBound := C13SmallCliqueMarkedPathBound.paid G H qPos free
  refine ⟨fees,?_,?_⟩
  · have split := (liveEdgeSplit%) G H R apart
    rw [cover] at split
    rw [split]
    have rBound := C13Order45TuranReturn.inducedCap (r:=clique T.a) G R T.maximal
    have cross : directed G H R≤H.card*R.card := by
      rw [directed_rows]
      have each (z : Fin n) (_ : z∈H) : (row G R z).card≤R.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have sum := Finset.sum_le_sum each
      rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
    omega
  let S := W \ H
  have hs : Disjoint H S := Finset.disjoint_left.mpr (fun _ h s=>(Finset.mem_sdiff.mp s).2 h)
  have full : H∪S=W := Finset.union_sdiff_of_subset sub
  have sSize : S.card=W.card-H.card := Finset.card_sdiff_of_subset sub
  have sizeS := Finset.card_le_card (Finset.sdiff_subset : S⊆W)
  have sizeW : W.card≤34 := width
  have sBound := C13SmallCliqueExteriorCaps.paid G S (by omega) avoid
  have split := (liveEdgeSplit%) G H S hs
  rw [full] at split
  have live (z : Fin n) (hz : z∈W) : (row G H z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
    let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      W (sub xH) hz (sub yH) ne ((relation G).symmetric zx) zy
    exact noReturn T length tag avoid (sub xH) (sub yH)
      (Finset.mem_filter.mp xH).2 (Finset.mem_filter.mp yH).2 P
  have left := Finset.sum_le_sum (s:=H) (fun z hz=>live z (sub hz))
  have right := Finset.sum_le_sum (s:=S) (fun z hz=>live z (Finset.sdiff_subset hz))
  rw [←directed_rows,diagonal,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at left
  rw [←directed_rows,symmetric G S H,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at right
  rw [←sSize,split]
  omega

#print axioms paid
end Erdos556External.C13Order47FiveFifteenLight
