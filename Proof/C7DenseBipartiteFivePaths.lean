module
import all C13PathsOnDisjointSets
import Mathlib.Data.Fin.VecNotation

/-! Prescribed opposite endpoints in the almost complete cuts used
after deletion at order fourteen. Missing cross-edges are charged by
their actual column. -/
namespace Erdos556External.C7DenseBipartiteFivePaths

open RamseyC9
open C13PathsOnDisjointSets (On)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

noncomputable def defects {n : Nat} (G : Graph n) (A B : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (A ×ˢ B).filter (fun p=>¬G.Adj p.1 p.2)

theorem defect {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (a b : Fin n) :
    (a,b)∈defects G A B ↔ a∈A ∧ b∈B ∧ ¬G.Adj a b := by
  simp only [defects,Finset.mem_filter,Finset.mem_product, and_assoc]

private theorem fresh {α : Type} [DecidableEq α] (S R : Finset α) (many : R.card<S.card) :
    ∃ x∈S,x∉R := by
  obtain ⟨x,hx,off⟩ := Finset.exists_mem_notMem_of_card_lt_card many
  exact ⟨x,hx,off⟩

private theorem two_small {α : Type} [DecidableEq α] (x y : α) : ({x,y} : Finset α).card≤2 :=
  (Finset.card_insert_le _ _).trans_eq (by simp)

private theorem three_small {α : Type} [DecidableEq α] (x y z : α) :
    ({x,y,z} : Finset α).card≤3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (two_small y z))

private theorem path {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (apart : Disjoint A B)
    {x a c y b d : Fin n} (xA : x∈A) (aA : a∈A) (cA : c∈A) (yB : y∈B) (bB : b∈B) (dB : d∈B)
    (xa : x≠a) (xc : x≠c) (ac : a≠c) (yb : y≠b) (yd : y≠d) (bd : b≠d)
    (xb : G.Adj x b) (ba : G.Adj b a) (ad : G.Adj a d) (dc : G.Adj d c) (cy : G.Adj c y) :
    Nonempty (On G 5 x y (↑(A∪B) : Set (Fin n))) := by
  let label : Fin 6→Fin n := ![x,b,a,d,c,y]
  have across : ∀ u∈A,∀ v∈B,u≠v := fun u hu v hv eq=>Finset.disjoint_left.mp apart hu (eq.symm ▸ hv)
  have once : Function.Injective label := by
    intro u v eq
    fin_cases u <;> fin_cases v <;>
      first
      | rfl
      | exact (xa eq).elim
      | exact (xa eq.symm).elim
      | exact (xc eq).elim
      | exact (xc eq.symm).elim
      | exact (ac eq).elim
      | exact (ac eq.symm).elim
      | exact (yb eq).elim
      | exact (yb eq.symm).elim
      | exact (yd eq).elim
      | exact (yd eq.symm).elim
      | exact (bd eq).elim
      | exact (bd eq.symm).elim
      | exact (across _ xA _ yB eq).elim
      | exact (across _ xA _ bB eq).elim
      | exact (across _ xA _ dB eq).elim
      | exact (across _ aA _ yB eq).elim
      | exact (across _ aA _ bB eq).elim
      | exact (across _ aA _ dB eq).elim
      | exact (across _ cA _ yB eq).elim
      | exact (across _ cA _ bB eq).elim
      | exact (across _ cA _ dB eq).elim
      | exact (across _ xA _ yB eq.symm).elim
      | exact (across _ xA _ bB eq.symm).elim
      | exact (across _ xA _ dB eq.symm).elim
      | exact (across _ aA _ yB eq.symm).elim
      | exact (across _ aA _ bB eq.symm).elim
      | exact (across _ aA _ dB eq.symm).elim
      | exact (across _ cA _ yB eq.symm).elim
      | exact (across _ cA _ bB eq.symm).elim
      | exact (across _ cA _ dB eq.symm).elim
  refine ⟨⟨⟨label,once,rfl,rfl,?_⟩,?_⟩⟩
  · intro i
    fin_cases i
    · exact xb
    · exact ba
    · exact ad
    · exact dc
    exact cy
  intro i
  fin_cases i
  · exact Finset.mem_union_left B xA
  · exact Finset.mem_union_right A bB
  · exact Finset.mem_union_left B aA
  · exact Finset.mem_union_right A dB
  · exact Finset.mem_union_left B cA
  exact Finset.mem_union_right A yB

theorem prescribed {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (apart : Disjoint A B)
    (left : 5≤A.card) (right : 7≤B.card) (budget : (defects G A B).card≤5)
    {x y : Fin n} (xA : x∈A) (yB : y∈B)
    (last : ∃ c∈A,c≠x ∧ G.Adj c y) :
    Nonempty (On G 5 x y (↑(A∪B) : Set (Fin n))) := by
  classical
  let missing := defects G A B
  let dirty := missing.image Prod.snd
  have dirtyLimit : dirty.card≤5 := Finset.card_image_le.trans budget
  have available : 5<(B.erase y).card := by
    have eq := Finset.card_erase_add_one yB
    omega
  obtain ⟨b,hb,clean⟩ := fresh (B.erase y) dirty (dirtyLimit.trans_lt available)
  have byNe : b≠y := (Finset.mem_erase.mp hb).1
  have bB : b∈B := (Finset.mem_erase.mp hb).2
  have cleanB (a : Fin n) (ha : a∈A) : G.Adj a b := by
    by_contra no
    exact clean (Finset.mem_image.mpr ⟨(a,b),(defect G A B a b).mpr ⟨ha,bB,no⟩,rfl⟩)
  obtain ⟨c,cA,cx,cy⟩ := last
  let W := (B.erase y).erase b
  have sizeW : 5≤W.card := by
    change 5≤((B.erase y).erase b).card
    have eq := Finset.card_erase_add_one hb
    omega
  have coords (d : Fin n) (hd : d∈W) : d∈B ∧ y≠d ∧ b≠d := by
    obtain ⟨db,hd'⟩ := Finset.mem_erase.mp hd
    obtain ⟨dy,mem⟩ := Finset.mem_erase.mp hd'
    exact ⟨mem,dy.symm,db.symm⟩
  by_contra noPath
  have paid (d : Fin n) (hd : d∈W) : ∃ a : Fin n,(a,d)∈missing := by
    obtain ⟨dB,yd,bd⟩ := coords d hd
    by_cases cross : G.Adj c d
    · obtain ⟨a,aA,freshA⟩ := fresh A ({x,c}:Finset (Fin n))
        (lt_of_le_of_lt (two_small x c) (by omega))
      have ax : a≠x := fun h=>freshA (by simp [h])
      have ac : a≠c := fun h=>freshA (by simp [h])
      have miss : ¬G.Adj a d := fun edge=>noPath
        (path G A B apart xA aA cA yB bB dB ax.symm cx.symm ac byNe.symm yd bd
          (cleanB x xA) (G.symmetric (cleanB a aA)) edge (G.symmetric cross) cy)
      exact ⟨a,(defect G A B a d).mpr ⟨aA,dB,miss⟩⟩
    exact ⟨c,(defect G A B c d).mpr ⟨cA,dB,cross⟩⟩
  choose first firstPaid using paid
  let matched : W → missing := fun d=>⟨(first d.val d.property,d.val),firstPaid d.val d.property⟩
  have injective : Function.Injective matched := by
    intro d e h
    exact Subtype.ext (congrArg Prod.snd (congrArg Subtype.val h))
  have enough := Fintype.card_le_of_injective matched injective
  rw [Fintype.card_coe,Fintype.card_coe] at enough
  have exactCount : W.card=missing.card := by
    change missing.card≤5 at budget
    omega
  have equalSize : Fintype.card W=Fintype.card missing := by simpa using exactCount
  have all : Function.Surjective matched :=
    ((Fintype.bijective_iff_injective_and_card matched).mpr ⟨injective,equalSize⟩).2
  have uniqueIn (a b' d : Fin n) (ha : (a,d)∈missing) (hb : (b',d)∈missing) : a=b' := by
    obtain ⟨v,ev⟩ := all ⟨(a,d),ha⟩
    obtain ⟨w,ew⟩ := all ⟨(b',d),hb⟩
    have one : v.val=d := congrArg Prod.snd (congrArg Subtype.val ev)
    have two : w.val=d := congrArg Prod.snd (congrArg Subtype.val ew)
    have same : v=w := Subtype.ext (one.trans two.symm)
    rw [same] at ev
    exact congrArg Prod.fst (congrArg Subtype.val (ev.symm.trans ew))
  have column (d : Fin n) (hd : d∈W) : ¬G.Adj c d := by
    obtain ⟨dB,yd,bd⟩ := coords d hd
    intro edge
    obtain ⟨a,aA,fa⟩ := fresh A ({x,c}:Finset (Fin n))
      (lt_of_le_of_lt (two_small x c) (by omega))
    obtain ⟨a',a'A,fa'⟩ := fresh A ({x,c,a}:Finset (Fin n))
      (lt_of_le_of_lt (three_small x c a) (by omega))
    have missingAt (t : Fin n) (ht : t∈A) (hx : t≠x) (hc : t≠c) : (t,d)∈missing := by
      refine (defect G A B t d).mpr ⟨ht,dB,?_⟩
      intro present
      exact noPath (path G A B apart xA ht cA yB bB dB hx.symm cx.symm hc byNe.symm yd bd
        (cleanB x xA) (G.symmetric (cleanB t ht)) present (G.symmetric edge) cy)
    have firstMiss := missingAt a aA (fun h=>fa (by simp [h])) (fun h=>fa (by simp [h]))
    have secondMiss := missingAt a' a'A (fun h=>fa' (by simp [h])) (fun h=>fa' (by simp [h]))
    exact fa' (by simp [uniqueIn _ _ _ secondMiss firstMiss])
  have cleanOther (a d : Fin n) (aA : a∈A) (dB : d∈B) (different : a≠c) : G.Adj a d := by
    by_contra missingEdge
    have represented : (a,d)∈missing := (defect G A B a d).mpr ⟨aA,dB,missingEdge⟩
    obtain ⟨v,eq⟩ := all ⟨(a,d),represented⟩
    have same : v.val=d := congrArg Prod.snd (congrArg Subtype.val eq)
    have hd : d∈W := same ▸ v.property
    exact different (uniqueIn a c d represented ((defect G A B c d).mpr ⟨cA,dB,column d hd⟩))
  obtain ⟨v,vA,fv⟩ := fresh A ({x,c}:Finset (Fin n))
    (lt_of_le_of_lt (two_small x c) (by omega))
  obtain ⟨a,aA,fa⟩ := fresh A ({x,c,v}:Finset (Fin n))
    (lt_of_le_of_lt (three_small x c v) (by omega))
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<W.card by omega)
  obtain ⟨dB,yd,bd⟩ := coords d hd
  exact noPath (path G A B apart xA aA vA yB bB dB
    (fun h=>fa (by simp [h])) (fun h=>fv (by simp [h])) (fun h=>fa (by simp [h])) byNe.symm yd bd
    (cleanB x xA) (G.symmetric (cleanB a aA)) (cleanOther a d aA dB (fun h=>fa (by simp [h])))
    (G.symmetric (cleanOther v d vA dB (fun h=>fv (by simp [h])))) (cleanOther v y vA yB (fun h=>fv (by simp [h]))))

#print axioms prescribed
end Erdos556External.C7DenseBipartiteFivePaths
