module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13Order43ExteriorLedger

/-! Christian Hissibini, private. In the 29-vertex exterior, the only
numerical row needs a full six-contact vertex. Its four-contact
neighbours cannot share it as their middle vertex. -/
namespace Erdos556External.C13Order44Triangle11

open RamseyC12 C13PathsOnDisjointSets C13ColourSmallCliqueReturns
open C13SmallCliquePhysicalCut (exterior)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13Order43MotifPaid (support)
open C13Order49AnchorWindows (contacts contact_iff)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

macro "older%" mod:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore mod.getId name.getId))

private abbrev V := C13Order41ContactModel.V 0
private abbrev model := (older% C13Order42TriangleWindows Erdos556External.C13Order42TriangleWindows.model)
private abbrev arm := (older% C13Order42TriangleWindows Erdos556External.C13Order42TriangleWindows.arm)

private theorem armReturn : (model 6).all (fun A=>(arm A).all
    (fun B=>B.any (fun a=>B.any (C13Order43MotifModel.connects 0 9 a))))=true := by decide +kernel

private theorem atMostOne {n : Nat} {G : Graph n} {T : Triangular G}
    (h : C13Order43MotifEmbedding.ModeOf T 0) (avoid : ¬G.ContainsCycle 13)
    {x : Fin n} (hx : x∈exterior T) (full : 6≤(support h x).length) :
    ((row G (exterior T) x).filter (fun y=>(support h y).length=4)).card≤1 := by
  classical
  let old : C13Order41ContactEmbedding.ModeOf T 0 := ⟨h.length,h.clique⟩
  let A := (C13Order41ContactPaid.support old x).take 6
  have aSub : A.Sublist (C13Order41ContactPaid.support old x) := List.take_sublist _ _
  have aOK := (older% C13Order42TriangleWindows Erdos556External.C13Order42TriangleWindows.fits)
    old hx avoid aSub (show A.length=6 from by simp [A,show 6≤(C13Order41ContactPaid.support old x).length from full])
  have belongs {y : Fin n} (hy : y∈exterior T) (degree : (support h y).length=4) (xy : (relation G).Adj x y) :
      C13Order41ContactPaid.support old y∈arm A := by
    let B := C13Order41ContactPaid.support old y
    have self : B.Sublist (C13Order41ContactPaid.support old y) := List.Sublist.refl _
    refine List.mem_filter.mpr ⟨(older% C13Order42TriangleWindows Erdos556External.C13Order42TriangleWindows.fits)
      old hy avoid self degree,?_⟩
    exact (Bool.not_eq_true' _).mpr
      ((older% C13Order42TriangleWindows Erdos556External.C13Order42TriangleWindows.no_link_edge)
        old hx hy avoid xy aSub self)
  apply Finset.card_le_one.mpr
  intro y hY z hZ
  obtain ⟨nearY,feeY⟩ := Finset.mem_filter.mp hY
  obtain ⟨nearZ,feeZ⟩ := Finset.mem_filter.mp hZ
  obtain ⟨hy,xy⟩ := Finset.mem_filter.mp nearY
  obtain ⟨hz,xz⟩ := Finset.mem_filter.mp nearZ
  have yOK := belongs hy feeY xy
  have zOK := belongs hz feeZ xz
  have unique := of_decide_eq_true (List.all_eq_true.mp
    (older% C13Order42TriangleWindows Erdos556External.C13Order42TriangleWindows.unique_arm) A aOK)
  change (arm A).length≤1 at unique
  have same : C13Order41ContactPaid.support old y=C13Order41ContactPaid.support old z := by
    cases eq : arm A with
    | nil => simp [eq] at yOK
    | cons B rest =>
      rw [eq] at unique yOK zOK
      have empty : rest=[] := List.eq_nil_of_length_eq_zero (by simpa using unique)
      rw [empty] at yOK zOK
      exact (List.mem_singleton.mp yOK).trans (List.mem_singleton.mp zOK).symm
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp armReturn A aOK) _ yOK)
  obtain ⟨b,hb,route⟩ := List.any_eq_true.mp found
  by_contra ne
  let initial := (older% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
    hy hx ((relation G).symmetric xy)
  have xzNe : x≠z := fun eq=>(relation G).loopless z (eq ▸ xz)
  have fresh (i : Fin 2) : initial.path.vertex i≠z := by
    fin_cases i
    · exact ne
    exact xzNe
  let P := (older% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.onSet)
    (exterior T) initial fresh hz xz
  have ha' : a∈contacts G (C13Order43MotifEmbedding.embedding h) y :=
    (contact_iff G _ _ _).mpr ((List.mem_filter.mp (show a∈support h y from ha)).2)
  have hbOld : b∈C13Order41ContactPaid.support old z := same ▸ hb
  have hb' : b∈contacts G (C13Order43MotifEmbedding.embedding h) z :=
    (contact_iff G _ _ _).mpr ((List.mem_filter.mp
      (show b∈support h z from hbOld)).2)
  exact (older% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.conflictOn)
    h P (by decide) (by decide) (by decide) avoid ha' hb' route

private theorem exceptional : ∀ h : Fin 30,∀ e : Fin 211,
    e.val≤C13SmallCliqueExteriorCaps.cap (29-h.val)+29 →
    377≤48+e.val+116+2*h.val → h.val=2 ∧ 209≤e.val := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 377≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let h : C13Order43MotifEmbedding.ModeOf T 0 := ⟨length.symm,by rw [size];decide⟩
  let old : C13Order41ContactEmbedding.ModeOf T 0 := ⟨h.length,h.clique⟩
  let f (z : Fin n) := (support h z).length
  let M := W.filter (fun x=>5≤f x)
  let R := W\M
  let e := G.edgeCountIn W.toList
  have wSize : W.card=29 := width
  have sub : M⊆W := Finset.filter_subset _ _
  have apart : Disjoint M R := Finset.disjoint_left.mpr (fun _ hM hR=>(Finset.mem_sdiff.mp hR).2 hM)
  have whole : M∪R=W := Finset.union_sdiff_of_subset sub
  have sizes := Finset.card_union_of_disjoint apart
  rw [whole,wSize] at sizes
  have charge := (liveEdgeSplit%) G M R apart
  rw [whole] at charge
  have many := Finset.sum_le_sum (s:=W)
    ((older% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.once_by_two) T h avoid)
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,wSize] at many
  have mixed : directed G W M=directed G M M+directed G R M := by
    rw [←whole,directed_rows,Finset.sum_union apart,←directed_rows,←directed_rows]
  rw [mixed,diagonal,symmetric G R M] at many
  have rCap := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  have wCap := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at wCap
  change e≤210 at wCap
  have interior : e≤C13SmallCliqueExteriorCaps.cap (29-M.card)+29 := by
    rw [show 29-M.card=R.card by omega]
    change e=G.edgeCountIn M.toList+G.edgeCountIn R.toList+directed G M R at charge
    omega
  have rFee (z : Fin n) (hz : z∈R) : f z≤4 := by
    obtain ⟨inW,notM⟩ := Finset.mem_sdiff.mp hz
    by_contra! big
    exact notM (Finset.mem_filter.mpr ⟨inW,big⟩)
  have rowM (z : Fin n) (hz : z∈M) : f z≤6 := C13Order43MotifPaid.row_le h (sub hz) avoid
  have main := (older% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid h
  have fee : fixed T.a 0=48 := by rw [size];decide
  rw [fee] at main
  change G.edgeCount≤48+e+(∑ z∈W,f z) at main
  have split := Finset.sum_union (f:=f) apart
  rw [whole] at split
  have left := Finset.sum_le_sum (s:=M) rowM
  have right := Finset.sum_le_sum (s:=R) rFee
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at left right
  have large : 377≤48+e+116+2*M.card := by omega
  let mIndex : Fin 30 := ⟨M.card,by omega⟩
  let eIndex : Fin 211 := ⟨e,by omega⟩
  have both := exceptional mIndex eIndex interior large
  have m2 : M.card=2 := both.1
  have e209 : 209≤e := both.2
  have existsFull : ∃ x∈M,6≤f x := by
    by_contra! noFull
    have fee (x : Fin n) (hx : x∈M) : f x≤5 := by have := noFull x hx;omega
    have count := Finset.sum_le_sum fee
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,m2] at count
    omega
  obtain ⟨x,xM,full⟩ := existsFull
  have hx := sub xM
  let D := W.erase x
  have sep : Disjoint ({x} : Finset (Fin n)) D := Finset.disjoint_left.mpr (by
    intro z hz hd
    obtain rfl := Finset.mem_singleton.mp hz
    exact Finset.notMem_erase _ _ hd)
  have cover : ({x} : Finset (Fin n))∪D=W := by rw [Finset.singleton_union];exact Finset.insert_erase hx
  have paid := (liveEdgeSplit%) G {x} D sep
  rw [cover,directed_rows,Finset.sum_singleton] at paid
  have empty : G.edgeCountIn ({x} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
  rw [empty,Nat.zero_add] at paid
  have dSize : D.card=28 := by rw [Finset.card_erase_of_mem hx,wSize]
  have dCap := C13SmallCliqueExteriorCaps.paid G D (by omega) avoid
  rw [dSize] at dCap
  change G.edgeCountIn D.toList≤196 at dCap
  have degree : 13≤(row G W x).card := by
    have sub : row G D x⊆row G W x := Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    have gain := Finset.card_le_card sub
    change e=G.edgeCountIn D.toList+(row G D x).card at paid
    omega
  let L := (row G W x).filter (fun y=>f y≤3)
  let Four := (row G W x).filter (fun y=>f y=4)
  have two : Four.card≤1 := atMostOne h avoid hx full
  have sides : Four∪L=row G W x := by
    ext y
    constructor
    · exact fun hy=>(Finset.mem_union.mp hy).elim
        (fun hh=>(Finset.mem_filter.mp hh).1) (fun hh=>(Finset.mem_filter.mp hh).1)
    intro hy
    obtain ⟨yW,xy⟩ := Finset.mem_filter.mp hy
    have pay : f y≤4 := by
      by_contra! hot
      exact C13Order42TriangleWindows.no_high_neighbour old hx yW avoid full hot xy
    by_cases four : f y=4
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy,four⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy,by omega⟩)
  have low : 12≤L.card := by
    have limit := Finset.card_union_le Four L
    rw [sides] at limit
    omega
  have lSub : L⊆R := by
    intro y hy
    obtain ⟨spot,yFee⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp spot).1,
      fun yes=>by have := (Finset.mem_filter.mp yes).2;omega⟩
  have bound (y : Fin n) (hy : y∈R) : f y+(if y∈L then 1 else 0)≤4 := by
    by_cases inc : y∈L
    · have small := (Finset.mem_filter.mp inc).2
      change f y≤3 at small
      simp [inc]
      omega
    simpa [inc] using rFee y hy
  have ledger := Finset.sum_le_sum bound
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,
    show R.filter (·∈L)=L from by
      ext z
      exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨lSub hz,hz⟩⟩] at ledger
  omega

#print axioms excludes
end Erdos556External.C13Order44Triangle11
