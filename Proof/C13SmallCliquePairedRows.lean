module
import all C13ColourAfterOrder39

/-! Christian Hissibini, private. A return inside one side of the
dense bipartite exterior limits the span of attachments to the ear. -/
namespace Erdos556External.C13SmallCliquePairedRows

open RamseyC12 C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13SmallCliqueMarkedBlocks (threshold)
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueEarGeometry (slots witnessed)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueTenRowLedger (row by_image)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n}

private theorem gapTable : ∀ a : Fin 3,∀ p i j : Fin 21,11 ≤ p.val→i.val+5 ≤ j.val→j.val ≤ p.val→
    ∃ r : Fin 5,0 < r.val ∧ threshold a ≤ i.val+2*r.val+2+(p.val-j.val) ∧
      i.val+2*r.val+2+(p.val-j.val) < p.val := by decide +kernel

private theorem paired {T : Triangular G} (brief : T.route.length ≤ 20)
    {A B : Finset (Fin n)} (apart : Disjoint A B) (outside : A∪B⊆exterior T)
    (t : Nat) (room : 5 ≤ (C13SixGoodCut.kept G A B t).card) (balance : 4 ≤ B.card-2*t)
    {x y : Fin n} (hx : x∈C13SixGoodCut.kept G A B t) (hy : y∈C13SixGoodCut.kept G A B t)
    (different : x≠y) {i j : Nat} (ix : i∈slots T.route x) (jy : j∈slots T.route y) (far : i+5 ≤ j) :
    False := by
  obtain ⟨i,rfl,first⟩ := (witnessed T.route x i).mp ix
  obtain ⟨j,rfl,last⟩ := (witnessed T.route y j).mp jy
  have iTop := i.isLt
  have jTop := j.isLt
  let p : Fin 21 := ⟨T.route.length,by omega⟩
  obtain ⟨r,pos,lo,hi⟩ := gapTable T.a p ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ T.long far (by change j.val ≤ T.route.length;omega)
  obtain ⟨W⟩ := C13SixGoodCut.even G apart t pos (by have := r.isLt;omega)
    (by have := r.isLt;omega) hx hy different
  let M := T.route
  let P := M.route.path
  let U := segment P 0 i (Nat.zero_le _)
  let V := segment P j (Fin.last M.length) (Nat.le_of_lt_succ j.isLt)
  have sepU : Disjoint (Interval P 0 i) (↑(A∪B) : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨k,_,_,eq⟩ hz
    exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path)
      (outside hz) ⟨k,eq⟩
  have sepV : Disjoint ((Interval P 0 i)∪(↑(A∪B) : Set (Fin n))) (Interval P j (Fin.last M.length)) := by
    apply Set.disjoint_union_left.mpr
    refine ⟨disjoint P 0 i j (Fin.last M.length) (by omega),?_⟩
    apply Set.disjoint_left.mpr
    rintro z hz ⟨k,_,_,eq⟩
    exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path)
      (outside hz) ⟨k,eq⟩
  let Q := connect (connect U W sepU ((G.symm _ _).trans first)) V sepV last
  let k := i.val-0+1+2*r.val+1+(M.length-j.val)
  let P' : (relation G).SimplePath k M.route.x M.route.y := Q.path.reframe P.first P.last
  have fresh (u : Fin (k+1)) : P'.vertex u∉Set.range T.vertices := by
    rcases Q.contained u with (⟨j,_,_,eq⟩|ext)|⟨j,_,_,eq⟩
    · exact eq ▸ M.route.exterior j
    · exact (earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique)
        (outside ext)
    exact eq ▸ M.route.exterior j
  have same : M.length=T.route.length := rfl
  change threshold T.a ≤ i.val+2*r.val+2+(T.route.length-j.val) at lo
  change i.val+2*r.val+2+(T.route.length-j.val) < T.route.length at hi
  have fit : threshold T.a ≤ k := by dsimp [k];omega
  have lower := M.minimal k fit ⟨M.route.x,M.route.y,M.route.a,M.route.b,M.route.distinct,
    M.route.first,M.route.last,P',fresh⟩
  dsimp [k] at lower
  omega

private theorem farPair {T : Triangular G} {x : Fin n} (out : x∈exterior T)
    (large : 3 < (slots T.route x).card) :
    ∃ i∈slots T.route x,∃ j∈slots T.route x,i+5 ≤ j := by
  classical
  let S := slots T.route x
  change 3 < S.card at large
  let i := S.min' (Finset.card_pos.mp (by omega : 0 < S.card))
  have hi : i∈S := Finset.min'_mem _ _
  by_contra! no
  have sub : S⊆Finset.Icc i (i+2) := by
    intro j hj
    have order := Finset.min'_le _ _ hj
    have top := no i hi j hj
    by_contra! outside
    have upper : i+2 < j := by
      by_contra! bound
      exact outside (Finset.mem_Icc.mpr ⟨order,bound⟩)
    have gap := C13SmallCliqueEarGeometry.separated T.route
      ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out)
      ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) out) hi hj (show i+3 ≤ j by omega)
    have tMax : threshold T.a ≤ 9 := by
      have h := T.a.isLt
      unfold threshold C13SmallCliqueMarkedBlocks.base
      omega
    have long := T.long
    omega
  have cap := Finset.card_le_card sub
  rw [Nat.card_Icc] at cap
  change 3 < S.card at large
  omega

theorem paid {T : Triangular G} (brief : T.route.length ≤ 20) {A B : Finset (Fin n)}
    (apart : Disjoint A B) (outside : A∪B⊆exterior T) (t : Nat)
    (room : 5 ≤ (C13SixGoodCut.kept G A B t).card) (balance : 4 ≤ B.card-2*t) :
    ∑ z∈C13SixGoodCut.kept G A B t,(row G (pathSet T) z).card ≤ 
      3*(C13SixGoodCut.kept G A B t).card+3 := by
  classical
  let U := C13SixGoodCut.kept G A B t
  let w (z : Fin n) := (slots T.route z).card
  have same (z : Fin n) : (row G (pathSet T) z).card=w z :=
    (earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount) T z
  simp_rw [same]
  change (∑ z∈U,w z) ≤ 3*U.card+3
  have out {z : Fin n} (hz : z∈U) : z∈exterior T :=
    outside (Finset.mem_union_left _ (Finset.mem_filter.mp hz).1)
  by_cases no : ∀ z∈U,w z ≤ 3
  · have cost := Finset.sum_le_sum (s:=U) no
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm U.card] at cost
    exact cost.trans (by omega)
  push Not at no
  obtain ⟨z,hz,far⟩ := no
  obtain ⟨i,hi,j,hj,span⟩ := farPair (out hz) far
  have others (x : Fin n) (hx : x∈U.erase z) : w x ≤ 3 := by
    obtain ⟨different,xU⟩ := Finset.mem_erase.mp hx
    by_contra! large
    obtain ⟨u,hu,v,hv,wide⟩ := farPair (out xU) large
    by_cases first : u+5 ≤ j
    · exact paired brief apart outside t room balance xU hz different hu hj first
    have last : i+5 ≤ v := by omega
    exact paired brief apart outside t room balance hz xU different.symm hi hv last
  have b1 := Finset.sum_le_sum (s:=U.erase z) others
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm (U.erase z).card] at b1
  have b2 := C13SmallCliqueRowBounds.any T (by omega) (out hz)
  have tally := Finset.sum_erase_add U w hz
  have size := Finset.card_erase_add_one hz
  change w z ≤ 6 at b2
  change (∑ z∈U,w z) ≤ 3*U.card+3
  omega

#print axioms paid
end Erdos556External.C13SmallCliquePairedRows
