module
import all C13SixFourWalkBound
import all C13SixChordRowLimits
import all C13SixFourExcess

/-! Christian Hissibini, private. Split the actual marked vertices
according to whether their two- or four-edge returns exist. Each
witness debits both endpoints, while absence bounds the edges. -/
namespace Erdos556External.C13SixMarkedReturnDebits

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13SixChordRowLimits
open C13CliqueTenRowLedger (row directed_rows)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

def lengthLoss (t : Fin 6) (k : Nat) : Nat :=
  2*(3-(if t=5 then 1 else 0)-contactCap t.val k)

def markLoss (t : Fin 6) (h : Nat) : Nat :=
  if t=5 then h else 0

private noncomputable def fee (M : Shortest G f 6) (W : Finset (Fin n)) : Nat :=
  ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))

private def pathTwo (W : Finset (Fin n)) {x z y : Fin n} (xW : x∈W) (zW : z∈W) (yW : y∈W)
    (ne : x≠y) (first : G.adj x z=true) (second : G.adj z y=true) :
    On (relation G) 2 x y (↑W : Set (Fin n)) := by
  have xz : x≠z := by rintro rfl;simp [G.loopless] at first
  have zy : z≠y := by rintro rfl;simp [G.loopless] at second
  let route : Fin 3→Fin n := ![x,z,y]
  have simple : Function.Injective route := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [route,ne,ne.symm,xz,xz.symm,zy,zy.symm] at eq ⊢
  refine ⟨⟨route,simple,rfl,rfl,?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact first
    exact second
  intro i
  fin_cases i
  · exact xW
  · exact zW
  exact yW

private theorem row_count (M : Shortest G f 6) (W : Finset (Fin n)) :
    fee M W≤(∑ x∈W,(slots M x).card)+W.card := by
  let U := W.filter (fun x=>0<(attachments G f x).card)
  have sub := Finset.card_le_card (Finset.filter_subset (fun x=>0<(attachments G f x).card) W)
  unfold fee
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  omega

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    (W : Finset (Fin n)) (outside : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6) (shape : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c) :
    let H := marked G f W
    let L := W\H
    let rows := ∑ x∈W,((slots M x).card+(if 0<(attachments G f x).card then 1 else 0))
    rows+markLoss t H.card≤4*W.card+4 ∧
    (G.edgeCountIn H.toList≤H.card/2 ∧ directed G H L≤L.card ∨
      (2≤H.card ∧ rows+markLoss t H.card+lengthLoss t 2≤4*W.card+4)) ∧
    (G.edgeCountIn H.toList≤3*H.card/2 ∨
      (2≤H.card ∧ rows+markLoss t H.card+lengthLoss t 4≤4*W.card+4)) := by
  classical
  intro H L rows
  have hW : H⊆W := Finset.filter_subset _ _
  let unit := 3-(if t=5 then 1 else 0)
  let S := if t=5 then H else ∅
  have sW : S⊆W := by unfold S;split;exact hW;exact Finset.empty_subset _
  have stock : 3*S.card=unit*S.card+markLoss t H.card := by
    by_cases top : t=5 <;> simp [S,top,unit,markLoss] <;> omega
  have reach {x y : Fin n} (k : Fin 5) (hy : y∈H) (P : On (relation G) k.val x y (↑W : Set (Fin n))) :
      (slots M x).card≤contactCap t.val k.val := by
    obtain ⟨plain,chord⟩ := C13SixChordRowLimits.paid M long brief outside off k hy P
    rcases shape with rfl|⟨a,c,tag,edge⟩
    · exact plain
    have room : a.val+c.val≤4 := by have := t.isLt;omega
    exact (tag ▸ chord a c room edge)
  have onMarked (x : Fin n) (hx : x∈S) : (slots M x).card≤unit := by
    by_cases top : t=5
    · have xH : x∈H := by simpa [S,top] using hx
      let P : On (relation G) 0 x x (↑W : Set (Fin n)) :=
        ⟨RamseyC9.Graph.SimplePath.single (relation G) x,fun _=>hW xH⟩
      have count := reach 0 xH P
      have real : contactCap t.val 0=unit := by simpa [top,unit] using (show contactCap 5 0=2 by decide +kernel)
      exact count.trans_eq real
    simp [S,top] at hx
  have vanish : rows+markLoss t H.card≤4*W.card+4 := by
    let R := W\S
    have apart : Disjoint S R := Finset.disjoint_left.mpr (fun _ hs hr=>(Finset.mem_sdiff.mp hr).2 hs)
    have cover : S∪R=W := Finset.union_sdiff_of_subset sW
    have count := Finset.card_union_of_disjoint apart
    rw [cover] at count
    have quiet := Finset.sum_le_sum (s:=S) onMarked
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at quiet
    have rest := C13SixFourExcess.paid M long R (fun x hx=>outside x (Finset.mem_sdiff.mp hx).1)
      (fun x hx=>off x (Finset.mem_sdiff.mp hx).1)
    have balance : (∑ x∈W,(slots M x).card)=(∑ x∈S,(slots M x).card)+(∑ x∈R,(slots M x).card) := by
      rw [←Finset.sum_union apart,cover]
    have r := row_count M W
    change rows≤_ at r
    have z : S.card*unit=unit*S.card := Nat.mul_comm _ _
    omega
  have tally (Z : Finset (Fin n)) (incl : Z⊆W) (size : Z.card=2) (b : Nat)
      (small : ∀ x∈Z,(slots M x).card≤b)
      (used : t=5 → Z⊆H) :
      rows+markLoss t H.card+2*(unit-b)≤4*W.card+4 := by
    by_cases useless : unit≤b
    · simpa only [Nat.sub_eq_zero_of_le useless,Nat.mul_zero,Nat.add_zero] using vanish
    have strict : b<unit := lt_of_not_ge useless
    let U := S\Z
    let V := W\(S∪Z)
    have zSub : Z⊆W := incl
    have uSub : U⊆S := Finset.sdiff_subset
    have disUZ : Disjoint U Z := Finset.disjoint_left.mpr (fun _ hu hz=>(Finset.mem_sdiff.mp hu).2 hz)
    have covUZ : U∪Z=S∪Z := by ext x;simp [U]
    have disV : Disjoint (U∪Z) V := by
      rw [covUZ]
      exact Finset.disjoint_left.mpr (fun _ hs hv=>(Finset.mem_sdiff.mp hv).2 hs)
    have cover : (U∪Z)∪V=W := by
      rw [covUZ]
      exact Finset.union_sdiff_of_subset (Finset.union_subset sW zSub)
    have count := Finset.card_union_of_disjoint disV
    rw [cover,Finset.card_union_of_disjoint disUZ,size] at count
    have quiet := Finset.sum_le_sum (s:=U) (fun x hx=>onMarked x (uSub hx))
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at quiet
    have charged := Finset.sum_le_sum (s:=Z) small
    rw [Finset.sum_const,Nat.nsmul_eq_mul,size] at charged
    have rest := C13SixFourExcess.paid M long V (fun x hx=>outside x (Finset.mem_sdiff.mp hx).1)
      (fun x hx=>off x (Finset.mem_sdiff.mp hx).1)
    have total : (∑ x∈W,(slots M x).card)=(∑ x∈U,(slots M x).card)+(∑ x∈Z,(slots M x).card)+(∑ x∈V,(slots M x).card) := by
      rw [←Finset.sum_union disUZ,←Finset.sum_union disV,cover]
    have r := row_count M W
    change rows≤_ at r
    by_cases top : t=5
    · have since : Z⊆S := by simpa [S,top] using used top
      have eq := Finset.card_sdiff_of_subset since
      change U.card=S.card-Z.card at eq
      rw [size] at eq
      have fits := Finset.card_le_card since
      rw [size] at fits
      have uUnit : unit=2 := by simp [unit,top]
      rw [uUnit] at stock quiet ⊢
      omega
    · have uZero : U.card=0 := by simp [U,S,top]
      have uUnit : unit=3 := by simp [unit,top]
      have mZero : markLoss t H.card=0 := by simp [markLoss,top]
      rw [uZero,Nat.zero_mul] at quiet
      omega
  have endpoints {k : Fin 5} (pos : 0<k.val) {x y : Fin n}
      (hx : x∈H) (hy : y∈H) (Q : On (relation G) k.val x y (↑W : Set (Fin n))) :
      2≤H.card ∧ rows+markLoss t H.card+lengthLoss t k.val≤4*W.card+4 := by
    have ne : x≠y := by
      intro same
      have eq := congrArg Fin.val (Q.path.injective (Q.path.first.trans (same.trans Q.path.last.symm)))
      change 0=k.val at eq
      omega
    let Z : Finset (Fin n) := {x,y}
    have size : Z.card=2 := Finset.card_pair ne
    have sub : Z⊆H := Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
    have C := Finset.card_le_card sub
    have reverse : On (relation G) k.val y x (↑W : Set (Fin n)) :=
      ⟨Q.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using Q.contained i.rev⟩
    have small (v : Fin n) (hv : v∈Z) : (slots M v).card≤contactCap t.val k.val := by
      rcases (show v=x∨v=y from by simpa [Z] using hv) with rfl|rfl
      · exact reach k hy Q
      exact reach k hx reverse
    exact ⟨by omega,tally Z (sub.trans hW) size _ small (fun _=>sub)⟩
  refine ⟨vanish,?_,?_⟩
  · by_cases found : ∃ x∈H,∃ y∈H,Nonempty (On (relation G) 2 x y (↑W : Set (Fin n)))
    · obtain ⟨x,hx,y,hy,⟨Q⟩⟩ := found
      exact Or.inr (endpoints (k:=2) (by decide) hx hy Q)
    push Not at found
    have small (z : Fin n) (hz : z∈W) : (row G H z).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra ne
      obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
      obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
      letI := found x xH y yH
      exact isEmptyElim (pathTwo W (hW xH) hz (hW yH) ne ((G.symm _ _).trans zx) zy)
    have inner := Finset.sum_le_sum (s:=H) (fun x hx=>small x (hW hx))
    rw [←directed_rows,diagonal,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at inner
    have cut := Finset.sum_le_sum (s:=L) (fun x hx=>small x (Finset.mem_sdiff.mp hx).1)
    rw [←directed_rows,←symmetric G H L,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cut
    exact Or.inl ⟨by omega,cut⟩
  by_cases found : ∃ x y,Nonempty (On (relation G) 4 x y (↑H : Set (Fin n)))
  · obtain ⟨x,y,⟨P⟩⟩ := found
    exact Or.inr (endpoints (k:=4) (by decide) (head_mem P) (tail_mem P)
      ⟨P.path,fun i=>hW (P.contained i)⟩)
  push Not at found
  have free : C13SixFourWalkBound.Free G H := by
    rintro x y ⟨P⟩
    letI := found x y
    exact isEmptyElim P
  have bound := C13SixFourWalkBound.paid G H free
  exact Or.inl (by omega)

#print axioms paid
end Erdos556External.C13SixMarkedReturnDebits
