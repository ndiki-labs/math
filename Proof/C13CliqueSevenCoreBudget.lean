module
public meta import Lean.PrivateName
import all C13CliqueSevenCoreContacts
import all C13CliqueSevenMarkedEdges

/-! Christian Hissibini, private. Count the complete components of the
peeled cut and charge their marked vertices and active neighbors together. -/
namespace Erdos556External.C13CliqueSevenCoreBudget

open RamseyC12 C13CliqueTenRowLedger C13CliqueSevenBipartiteCore
open C13CliqueSevenCoreContacts C13PathsOnDisjointSets
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "splitMarkedCore%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

structure Count {n : Nat} (G : Graph n) (H X Y : Finset (Fin n)) where
  parts : Nat
  left_count : X.card=3*parts
  right_count : 3*parts≤Y.card
  cut : directed G X Y=3*Y.card
  left_edges : G.edgeCountIn X.toList≤3*parts
  outside_left : ∀ x∈X,∀ u∈H\X,G.adj x u≠true
  right_stable : ∀ x∈Y,∀ y∈Y,G.adj x y≠true

private theorem count_core {n : Nat} (G : Graph n) (H L : Finset (Fin n)) (apart : Disjoint H L)
    (freeFive : FreeFive G H L)
    (X Y : Finset (Fin n)) (ix : X⊆H) (iy : Y⊆L)
    (freeSix : C13CliqueSevenBipartiteCore.Free G X Y)
    (dX : ∀ u∈X,3≤(row G Y u).card) (dY : ∀ v∈Y,3≤(row G X v).card) :
    Nonempty (Count G H X Y) := by
  classical
  let claim (k : Nat) :=
    ∀ X Y : Finset (Fin n), X.card+Y.card=k → X⊆H → Y⊆L →
      C13CliqueSevenBipartiteCore.Free G X Y → (∀ u∈X,3≤(row G Y u).card) → (∀ v∈Y,3≤(row G X v).card) →
      Nonempty (Count G H X Y)
  have step (k : Nat) (ih : ∀ j < k,claim j) : claim k := by
    intro X Y sizes XH YL nSix dx dy
    by_cases none : X=∅
    · have noY : Y=∅ := by
        by_contra! some
        obtain ⟨v,vY⟩ := some
        have impossible := dy v vY
        simp [none,row] at impossible
      subst X
      subst Y
      exact ⟨⟨0,by simp,by simp,by simp [directed],by simp [Graph.edgeCountIn],by simp,by simp⟩⟩
    obtain ⟨a,aX⟩ := Finset.nonempty_iff_ne_empty.mpr none
    obtain ⟨C⟩ := component G X Y (apart.mono XH YL) nSix dx dy a aX
    let X' := X\C.left
    let Y' := Y\C.right
    have xSubset : X'⊆X := Finset.sdiff_subset
    have ySubset : Y'⊆Y := Finset.sdiff_subset
    have xCover : C.left∪X'=X := Finset.union_sdiff_of_subset C.left_sub
    have yCover : C.right∪Y'=Y := Finset.union_sdiff_of_subset C.right_sub
    have xSep : Disjoint C.left X' := Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
    have ySep : Disjoint C.right Y' := Finset.disjoint_left.mpr (fun _ h h' => (Finset.mem_sdiff.mp h').2 h)
    have xSize := Finset.card_union_of_disjoint xSep
    have ySize := Finset.card_union_of_disjoint ySep
    rw [xCover,C.left_size] at xSize
    rw [yCover] at ySize
    have keepX (v : Fin n) (vIn : v∈X') : row G Y' v=row G Y v := by
      ext z
      constructor
      · intro h
        obtain ⟨here,edge⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨ySubset here,edge⟩
      intro h
      obtain ⟨inY,edge⟩ := Finset.mem_filter.mp h
      have no : z∉C.right := by
        intro zRight
        have vN : v∈row G X z :=
          Finset.mem_filter.mpr ⟨xSubset vIn,(G.symm _ _).trans edge⟩
        rw [C.right_rows z zRight] at vN
        exact (Finset.mem_sdiff.mp vIn).2 vN
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inY,no⟩,edge⟩
    have keepY (v : Fin n) (vIn : v∈Y') : row G X' v=row G X v := by
      ext z
      constructor
      · intro h
        obtain ⟨here,edge⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨xSubset here,edge⟩
      intro h
      obtain ⟨inX,edge⟩ := Finset.mem_filter.mp h
      have no : z∉C.left := by
        intro zLeft
        have vN : v∈row G Y z :=
          Finset.mem_filter.mpr ⟨ySubset vIn,(G.symm _ _).trans edge⟩
        rw [C.left_rows z zLeft] at vN
        exact (Finset.mem_sdiff.mp vIn).2 vN
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inX,no⟩,edge⟩
    have newX (u : Fin n) (hu : u∈X') : 3≤(row G Y' u).card := by rw [keepX u hu];exact dx u (xSubset hu)
    have newY (u : Fin n) (hu : u∈Y') : 3≤(row G X' u).card := by rw [keepY u hu];exact dy u (ySubset hu)
    obtain ⟨rest⟩ := ih (X'.card+Y'.card) (by omega) X' Y' rfl
      (xSubset.trans XH) (ySubset.trans YL) (free_mono nSix xSubset ySubset) newX newY
    have rightCount := C.right_size
    have leftCount := rest.left_count
    have remainderCount := rest.right_count
    refine ⟨⟨rest.parts+1,by omega,by omega,?_,?_,?_,?_⟩⟩
    · have tally := cut_union_left G C.left X' Y xSep
      rw [xCover,directed_rows G C.left Y,directed_rows G X' Y] at tally
      have first : (∑ u∈C.left,(row G Y u).card)=3*C.right.card := by
        rw [show (∑ u∈C.left,(row G Y u).card)=∑ _u∈C.left,C.right.card from
          Finset.sum_congr rfl (fun u hu=>congrArg Finset.card (C.left_rows u hu)),
          Finset.sum_const,Nat.nsmul_eq_mul,C.left_size]
      have later : (∑ u∈X',(row G Y u).card)=directed G X' Y' := by
        rw [directed_rows]
        exact Finset.sum_congr rfl (fun u hu=>congrArg Finset.card (keepX u hu).symm)
      rw [first,later,rest.cut] at tally
      omega
    · have tally := (splitMarkedCore%) G C.left X' xSep
      rw [xCover] at tally
      have noEdges : directed G C.left X'=0 := by
        unfold directed
        apply Finset.sum_eq_zero
        intro u hu
        apply Finset.sum_eq_zero
        intro v hv
        exact ite_eq_right (no_marked_contact C apart XH YL freeFive hu (XH (xSubset hv))
          (Finset.mem_sdiff.mp hv).2)
      have cap := C13CliqueNineShortBudget.edges_cap G C.left
      rw [C.left_size] at cap
      have edges : G.edgeCountIn C.left.toList≤3 := cap.trans (by decide +kernel)
      have remainder := rest.left_edges
      omega
    · intro u uX v vOutside
      have disj := Finset.mem_union.mp (xCover.symm ▸ uX)
      obtain ⟨vH,absent⟩ := Finset.mem_sdiff.mp vOutside
      rcases disj with head|tail
      · exact no_marked_contact C apart XH YL freeFive head vH (fun h=>absent (C.left_sub h))
      exact rest.outside_left u tail v (Finset.mem_sdiff.mpr ⟨vH,fun h=>absent (xSubset h)⟩)
    intro u uY v vY
    have nearL (m r : Fin n) (mr : m∈C.right) (r' : r∈Y') : G.adj m r≠true := by
      obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<(row G X' r).card by have := newY r r';omega)
      obtain ⟨wIn,wJoin⟩ := Finset.mem_filter.mp hw
      exact stable_across C apart XH YL freeFive mr (YL (ySubset r')) (Finset.mem_sdiff.mp r').2
        (XH (xSubset wIn)) (Finset.mem_sdiff.mp wIn).2 wJoin
    have uCases := Finset.mem_union.mp (yCover.symm ▸ uY)
    have vCases := Finset.mem_union.mp (yCover.symm ▸ vY)
    rcases uCases with uBand|uOther <;> rcases vCases with vBand|vOther
    · exact stable_within C apart XH YL freeFive uBand vBand
    · exact nearL u v uBand vOther
    · exact fun edge=>nearL v u vBand uOther ((G.symm _ _).trans edge)
    exact rest.right_stable u uOther v vOther
  exact (Nat.strongRecOn (motive:=claim) (X.card+Y.card) step) X Y rfl ix iy freeSix dX dY

theorem paid {n : Nat} (G : Graph n) (H L A : Finset (Fin n)) (outside : Disjoint H L)
    (active : A⊆L) (freeFive : FreeFive G H L) (freeSix : C13CliqueSevenBipartiteCore.Free G H A) :
    ∃ V : Finset (Fin n),V⊆A ∧ ∃ t : Nat,3*t≤H.card ∧ 3*t≤V.card ∧
      (∀ x∈V,∀ y∈V,G.adj x y≠true) ∧ (t=0→V.card=0) ∧
      G.edgeCountIn H.toList+directed G H A+9*t≤4*H.card+2*A.card+V.card := by
  classical
  obtain ⟨core⟩ := C13CliqueSevenCorePeel.peel G 2 2 H A
  obtain ⟨measure⟩ := count_core G H L outside freeFive
    core.left core.right core.left_sub (core.right_sub.trans active)
    (free_mono freeSix core.left_sub core.right_sub) core.liveLeft core.liveRight
  refine ⟨core.right,core.right_sub,measure.parts,?_,measure.right_count,measure.right_stable,?_,?_⟩
  · exact measure.left_count ▸ Finset.card_le_card core.left_sub
  · intro zero
    have noLeft : core.left=∅ := Finset.card_eq_zero.mp (by rw [measure.left_count,zero])
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have degree := core.liveRight v hv
    simp [noLeft,row] at degree
  let remainder := H\core.left
  have inside : remainder⊆H := Finset.sdiff_subset
  have free : C13CliqueSevenMarkedEdges.Free G remainder := by
    rintro a b ⟨path⟩
    have first : a∈remainder := head_mem path
    have last : b∈remainder := tail_mem path
    exact freeFive a (inside first) b (inside last) ⟨⟨path.path,
      fun i=>Finset.mem_union_left L (inside (path.contained i))⟩⟩
  have sep : Disjoint core.left remainder := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have union : core.left∪remainder=H := Finset.union_sdiff_of_subset core.left_sub
  have count := Finset.card_union_of_disjoint sep
  rw [union,measure.left_count] at count
  have split := (splitMarkedCore%) G core.left remainder sep
  rw [union] at split
  have noEdges : directed G core.left remainder=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    exact ite_eq_right (measure.outside_left x hx y hy)
  have remainderBound := C13CliqueSevenMarkedEdges.paid G remainder free
  have tally := core.bill
  rw [measure.cut,measure.left_count] at tally
  have inner := measure.left_edges
  omega

#print axioms paid
end Erdos556External.C13CliqueSevenCoreBudget
