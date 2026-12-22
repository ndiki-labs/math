module
public meta import Lean.PrivateName
import all C13CliqueSixLongBudget
import all C13CliqueSixActiveCut

/-! Christian Hissibini, private. Couple a complete component of the
marked cut to the actual light edges belonging to and crossing its light side. -/
namespace Erdos556External.C13CliqueSixCoreLight

open RamseyC12 C13PathsOnDisjointSets C13CliqueSevenBipartiteCore
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "splitSixLight%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

variable {n : Nat} {G : Graph n} {H L X Y : Finset (Fin n)} {anchor : Fin n}

private theorem three {V : Type*} [DecidableEq V] {S : Finset V} (h : 3≤S.card) :
    ∃ a∈S,∃ b∈S,∃ c∈S,a≠b ∧ a≠c ∧ b≠c := by
  obtain ⟨A,inc,count⟩ := Finset.exists_subset_card_eq h
  let e := (finCongr count.symm).trans A.equivFin.symm
  let w : Fin 3 ↪ V := ⟨fun i=>(e i).val,fun _ _ eq=>e.injective (Subtype.ext eq)⟩
  have mem (i : Fin 3) : w i∈S := inc (e i).property
  refine ⟨w 0,mem 0,w 1,mem 1,w 2,mem 2,?_,?_,?_⟩
  · exact fun eq=>(by decide : (0:Fin 3)≠1) (w.injective eq)
  · exact fun eq=>(by decide : (0:Fin 3)≠2) (w.injective eq)
  exact fun eq=>(by decide : (1:Fin 3)≠2) (w.injective eq)

private theorem edge_of (C : CompleteComponent G X Y anchor) {x y : Fin n}
    (hx : x∈C.left) (hy : y∈C.right) : G.adj x y=true := by
  have there : y∈row G Y x := (C.left_rows x hx).symm ▸ hy
  exact (Finset.mem_filter.mp there).2

private theorem six (free : Free G H L) (a b c d e f g : Fin n)
    (start : a∈H) (finish : g∈H)
    (nodup : [a,b,c,d,e,f,g].Nodup) (inside : ∀ x∈[a,b,c,d,e,f,g],x∈H∪L)
    (ab : G.adj a b=true) (bc : G.adj b c=true) (cd : G.adj c d=true)
    (de : G.adj d e=true) (ef : G.adj e f=true) (fg : G.adj f g=true) : False := by
  let w : Fin 7→Fin n := ![a,b,c,d,e,f,g]
  have one : Function.Injective w := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nodup
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [w] at eq ⊢ <;> omega
  let P : (relation G).SimplePath 6 a g := ⟨w,one,rfl,rfl,by intro i;fin_cases i <;> assumption⟩
  exact free a start g finish ⟨⟨P,fun i=>inside (w i) (by fin_cases i <;> simp [w])⟩⟩

private theorem outside_degree (C : CompleteComponent G X Y anchor)
    (apart : Disjoint H L) (insideH : X⊆H) (insideL : Y⊆L)
    (free : Free G H L) {z : Fin n} (hz : z∈L\C.right) : (row G C.right z).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x xRow y yRow
  by_contra differ
  obtain ⟨xR,zx⟩ := Finset.mem_filter.mp xRow
  obtain ⟨yR,zy⟩ := Finset.mem_filter.mp yRow
  have enough : 3≤C.right.card := C.right_size
  obtain ⟨w,wR,avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset (Fin n)).card < C.right.card by simp [differ];omega)
  have wx : w≠x := fun eq=>avoid (by simp [eq])
  have wy : w≠y := fun eq=>avoid (by simp [eq])
  obtain ⟨a,aC,b,bC,c,cC,ab,ac,bc⟩ := three (by rw [C.left_size] : 3≤C.left.card)
  have aH := insideH (C.left_sub aC)
  have bH := insideH (C.left_sub bC)
  have cH := insideH (C.left_sub cC)
  have xL := insideL (C.right_sub xR)
  have yL := insideL (C.right_sub yR)
  have wL := insideL (C.right_sub wR)
  have zL := (Finset.mem_sdiff.mp hz).1
  have cross {u v : Fin n} (uh : u∈H) (vl : v∈L) : u≠v :=
    fun eq=>Finset.disjoint_left.mp apart uh (eq.symm ▸ vl)
  have xz : x≠z := fun eq=>(Finset.mem_sdiff.mp hz).2 (eq ▸ xR)
  have yz : y≠z := fun eq=>(Finset.mem_sdiff.mp hz).2 (eq ▸ yR)
  have wz : w≠z := fun eq=>(Finset.mem_sdiff.mp hz).2 (eq ▸ wR)
  apply six free a x z y b w c aH cH
  · simp [List.nodup_cons,ab,ac,bc,differ,wx.symm,wy.symm,wz.symm,xz,yz.symm,
      cross aH xL,cross aH zL,cross aH yL,cross aH wL,(cross bH xL).symm,(cross cH xL).symm,
      (cross bH zL).symm,(cross cH zL).symm,(cross bH yL).symm,(cross cH yL).symm,cross bH wL,(cross cH wL).symm]
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,false_or,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Finset.mem_union.mpr (by first | exact Or.inl (by assumption) | exact Or.inr (by assumption))
  · exact edge_of C aC xR
  · exact (G.symm _ _).trans zx
  · exact zy
  · exact (G.symm _ _).trans (edge_of C bC yR)
  · exact edge_of C bC wR
  exact (G.symm _ _).trans (edge_of C cC wR)

private theorem inside_degree (C : CompleteComponent G X Y anchor)
    (apart : Disjoint H L) (insideH : X⊆H) (insideL : Y⊆L)
    (free : Free G H L) (large : 4≤C.right.card) {y : Fin n} (hy : y∈C.right) :
    (row G C.right y).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x xRow z zRow
  by_contra differ
  obtain ⟨xR,yx⟩ := Finset.mem_filter.mp xRow
  obtain ⟨zR,yz⟩ := Finset.mem_filter.mp zRow
  have xy : x≠y := by rintro rfl;rw [G.loopless] at yx;cases yx
  have zDifferent : z≠y := by rintro rfl;rw [G.loopless] at yz;cases yz
  obtain ⟨w,wR,avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x,y,z} : Finset (Fin n)).card < C.right.card by
      have cap := Finset.card_insert_le x ({y,z} : Finset (Fin n))
      have second := Finset.card_insert_le y ({z} : Finset (Fin n))
      simp only [Finset.card_singleton] at second
      omega)
  have wx : w≠x := fun eq=>avoid (by simp [eq])
  have wy : w≠y := fun eq=>avoid (by simp [eq])
  have wz : w≠z := fun eq=>avoid (by simp [eq])
  obtain ⟨a,aC,b,bC,c,cC,ab,ac,bc⟩ := three (by rw [C.left_size] : 3≤C.left.card)
  have aH := insideH (C.left_sub aC)
  have bH := insideH (C.left_sub bC)
  have cH := insideH (C.left_sub cC)
  have xL := insideL (C.right_sub xR)
  have yL := insideL (C.right_sub hy)
  have zL := insideL (C.right_sub zR)
  have wL := insideL (C.right_sub wR)
  have cross {u v : Fin n} (uh : u∈H) (vl : v∈L) : u≠v :=
    fun eq=>Finset.disjoint_left.mp apart uh (eq.symm ▸ vl)
  apply six free a x y z b w c aH cH
  · simp [List.nodup_cons,ab,ac,bc,differ,wx.symm,wy.symm,wz.symm,xy,zDifferent.symm,
      cross aH xL,cross aH yL,cross aH zL,cross aH wL,(cross bH xL).symm,(cross cH xL).symm,
      (cross bH yL).symm,(cross cH yL).symm,(cross bH zL).symm,(cross cH zL).symm,cross bH wL,(cross cH wL).symm]
  · intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,false_or,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact Finset.mem_union.mpr (by first | exact Or.inl (by assumption) | exact Or.inr (by assumption))
  · exact edge_of C aC xR
  · exact (G.symm _ _).trans yx
  · exact yz
  · exact (G.symm _ _).trans (edge_of C bC zR)
  · exact edge_of C bC wR
  exact (G.symm _ _).trans (edge_of C cC wR)

def lightCap (l t : Nat) : Nat :=
  min (C13CliqueSixLongBudget.cap l) (C13CliqueSixLongBudget.cap (l-t)+(l-t)+(if t=3 then 3 else t/2))

theorem paid (C : CompleteComponent G X Y anchor)
    (apart : Disjoint H L) (insideH : X⊆H) (insideL : Y⊆L)
    (free : Free G H L) (room : L.card≤31) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn L.toList≤ lightCap L.card C.right.card := by
  classical
  let U := C.right
  let R := L\U
  have uL : U⊆L := C.right_sub.trans insideL
  have rL : R⊆L := Finset.sdiff_subset
  have dis : Disjoint R U := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp x).2 y)
  have cover : R∪U=L := Finset.union_comm R U ▸ Finset.union_sdiff_of_subset uL
  have rem : R.card=L.card-U.card := Finset.card_sdiff_of_subset uL
  have cut : directed G R U≤R.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=R)
      (fun x hx=>outside_degree C apart insideH insideL free hx)).trans_eq (by simp)
  have inner : G.edgeCountIn U.toList≤ (if U.card=3 then 3 else U.card/2) := by
    have min : 3≤U.card := C.right_size
    split
    · rename_i size
      have eCap := C13CliqueNineShortBudget.edges_cap G U
      rw [size] at eCap
      exact eCap.trans (by decide +kernel)
    have enough : 4≤C.right.card := by change 4≤U.card;omega
    have every (x : Fin n) (hx : x∈U) : (row G U x).card≤1 :=
      inside_degree C apart insideH insideL free enough hx
    have sum := Finset.sum_le_sum (s:=U) every
    rw [←directed_rows,diagonal,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
    omega
  have rest : G.edgeCountIn R.toList≤C13CliqueSixLongBudget.cap R.card :=
    C13CliqueSixRemainder.paid G R ((Finset.card_le_card rL).trans room) avoid
  have split := (splitSixLight%) G R U dis
  rw [cover] at split
  unfold lightCap
  apply le_min (C13CliqueSixRemainder.paid G L room avoid)
  change G.edgeCountIn L.toList≤C13CliqueSixLongBudget.cap (L.card-U.card)+(L.card-U.card)+
    (if U.card=3 then 3 else U.card/2)
  rw [←rem]
  omega

#print axioms paid
end Erdos556External.C13CliqueSixCoreLight
