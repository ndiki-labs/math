module
import all C13Order49TriangleEighteenContacts
import all C13Order47LongLightCharge
import all C13Order45CutBound
import all Erdos556.IndexedPaths

/-! Christian Hissibini, private. Turn the prescribed exterior-return
exclusion into bounds on both the light induced graph and the whole exterior. -/
namespace Erdos556External.C13Order49TriangleEighteenLight

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueExteriorCaps (cap paid)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13Order49TriangleEighteenContacts (len crown ret)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

open C13Order47LongLightCharge (high)

theorem paid {n : Nat} {G : Graph n} (T : Triangular G)
    (length : T.route.length=18) (tag : T.a=0) (avoid : ¬G.ContainsCycle 13) :
    let W := exterior T
    let L := light T
    let H := high T
    let R := L \ H
    (∑ z∈L,((C12CliqueExteriorPaths.attachments G T.vertices z).card+(slots T.route z).card))≤
      5*L.card+H.card ∧
      G.edgeCountIn L.toList≤2*H.card+H.card*R.card+
        SimpleGraph.turanNumber R.card (clique T.a)-
        (if 4≤H.card ∧ 2≤R.card then 1 else 0) := by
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
  have free : C13SmallCliqueMarkedPathBound.Free G H 5 := by
    rintro x y ⟨P⟩
    have hx : x∈H := head_mem P
    have hy : y∈H := tail_mem P
    exact C13Order49TriangleEighteenContacts.noReturn T 0 length tag avoid (sub hx) (sub hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      ⟨P.path,fun k=>sub (P.contained k)⟩
  have hBound := C13SmallCliqueMarkedPathBound.paid G H (by decide : 1≤5) free
  have rBound := C13Order45TuranReturn.inducedCap (r:=clique T.a) G R T.maximal
  have split := (liveEdgeSplit%) G H R apart
  rw [cover] at split
  have cross : directed G H R≤H.card*R.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈H) : (row G R z).card≤R.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have separated {x y : Fin n} (hx : x∈H) (hy : y∈R) : x≠y :=
    fun eq=>(Finset.disjoint_left.mp apart) hx (eq.symm ▸ hy)
  refine ⟨fees,?_⟩
  by_cases enough : 4≤H.card ∧ 2≤R.card
  · rw [ite_eq_left enough]
    by_cases complete : ∀ x∈H,∀ y∈R,G.adj x y=true
    · have none (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
          ¬(relation G).Adj x y := by
        intro xy
        have ne : x≠y := fun eq=>(relation G).loopless x (eq ▸ xy)
        let A := (H.erase x).erase y
        have yErase : y∈H.erase x := Finset.mem_erase.mpr ⟨ne.symm,hy⟩
        have aSize : 2≤A.card := by
          dsimp only [A]
          rw [Finset.card_erase_of_mem yErase,Finset.card_erase_of_mem hx]
          have := enough.1
          omega
        obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<A.card)
        obtain ⟨w,hw⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hz]
          omega : 0<(A.erase z).card)
        obtain ⟨r,hr⟩ := Finset.card_pos.mp (by have := enough.2;omega : 0<R.card)
        obtain ⟨s,hs⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hr]
          have := enough.2
          omega : 0<(R.erase r).card)
        have hsR := (Finset.mem_erase.mp hs).2
        have zData := Finset.mem_erase.mp hz
        have zData' := Finset.mem_erase.mp zData.2
        have wData := Finset.mem_erase.mp hw
        have wData' := Finset.mem_erase.mp wData.2
        have wData'' := Finset.mem_erase.mp wData'.2
        let P : Erdos556.OddWindows.Path (relation G).Adj 6 :=
          Erdos556.IndexedPaths.ofList [x,y,r,z,s,w]
            ⟨by
                simp [ne, separated hx hr, separated hx hsR, separated hy hr, separated hy hsR,
                  zData.1.symm,zData'.1.symm,wData.1.symm,wData'.1.symm,wData''.1.symm,
                  (separated zData'.2 hr).symm,separated zData'.2 hsR,
                  (separated wData''.2 hr).symm,(separated wData''.2 hsR).symm,
                  (Finset.mem_erase.mp hs).1.symm],
              .cons xy (.cons (complete y hy r hr) (.cons ((relation G).symmetric
                (complete z zData'.2 r hr)) (.cons (complete z zData'.2 s hsR)
                  (.cons ((relation G).symmetric (complete w wData''.2 s hsR)) (.single _)))))⟩ rfl
        have on : ∀ i,P.vertex i∈(H∪R : Finset (Fin n)) := by
          intro i
          fin_cases i <;>
            first
            | exact Finset.mem_union_left _ hx
            | exact Finset.mem_union_left _ hy
            | exact Finset.mem_union_left _ zData'.2
            | exact Finset.mem_union_left _ wData''.2
            | exact Finset.mem_union_right _ hr
            | exact Finset.mem_union_right _ hsR
        let Q : On (relation G) 5 x w (↑W : Set (Fin n)) :=
          ⟨⟨P.vertex,P.injective,rfl,rfl,P.step⟩,
            fun i=>lSub (cover ▸ on i)⟩
        exact C13Order49TriangleEighteenContacts.noReturn T 0 length tag avoid (sub hx)
          (sub wData''.2) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp wData''.2).2 Q
      have zero : G.edgeCountIn H.toList=0 := by
        have directedZero : directed G H H=0 := by
          unfold directed
          exact Finset.sum_eq_zero (fun x hx=>Finset.sum_eq_zero (fun y hy=>ite_eq_right (none x hx y hy)))
        rw [diagonal] at directedZero
        omega
      have room := enough.1
      omega
    push Not at complete
    obtain ⟨x,hx,y,hy,missing⟩ := complete
    have low : (row G R x).card<R.card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
      intro eq
      have inRow : y∈row G R x := eq.symm ▸ hy
      exact missing (Finset.mem_filter.mp inRow).2
    have save : directed G H R+1≤H.card*R.card := by
      rw [directed_rows,←Finset.sum_erase_add H _ hx]
      have each (z : Fin n) (_ : z∈H.erase x) : (row G R z).card≤R.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have counted := Finset.sum_le_sum each
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hx] at counted
      have pos : 0<H.card := Finset.card_pos.mpr ⟨x,hx⟩
      have extend : (H.card-1)*R.card+R.card=H.card*R.card := by
        calc
          _ = (H.card-1)*R.card+1*R.card := by rw [Nat.one_mul]
          _ = H.card*R.card := by rw [←Nat.add_mul,show H.card-1+1=H.card by omega]
      omega
    omega
  rw [ite_eq_right enough,Nat.sub_zero]
  omega

#print axioms paid
end Erdos556External.C13Order49TriangleEighteenLight
