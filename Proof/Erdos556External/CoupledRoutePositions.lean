module
public meta import Lean.PrivateName
import all Erdos556External.RoutePositionSelection
import Lean

/-! Private candidate, Christian Hissibini. Selected consumer: the coupled
path-component proof. Thirty-four physical routes, three position blocks,
twelve recruited indices; gap8 on P and gap3 on Q are proved jointly.
No graph enumeration and no arbitrary route ordering are used. -/
namespace Erdos556External.CoupledRoutePositions
open scoped BigOperators Classical
set_option autoImplicit false
macro "positionFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.RoutePositionSelection name.getId))

private theorem fiber_twelve (code:Fin 34 → Fin 3):
    ∃h:Fin 3,12 ≤ Fintype.card {i:Fin 34 // code i=h} := by
  classical
  let e:(Σh:Fin 3,{i:Fin 34 // code i=h})≃Fin 34:={
    toFun:=fun a=>a.2.val
    invFun:=fun i=>⟨code i,⟨i,rfl⟩⟩
    left_inv:=by
      intro a
      rcases a with ⟨h,⟨i,equal⟩⟩
      cases equal
      rfl
    right_inv:=by intro i;rfl }
  have total:=Fintype.card_congr e
  simp only [Fintype.card_sigma,Fintype.card_fin] at total
  by_contra absent
  have small (h:Fin 3):Fintype.card {i:Fin 34 // code i=h} ≤ 11 := by
    by_contra big
    exact absent ⟨h,by omega⟩
  have sumBound:=Finset.sum_le_sum (fun h (_:h∈(Finset.univ:Finset (Fin 3)))=>small h)
  have cap:(∑h:Fin 3,11)=33:=by decide
  rw [cap] at sumBound
  omega

set_option maxHeartbeats 4000000 in
private theorem separated_groups {p:Nat} (f:Fin 34 → Fin (p+1)) (injective:Function.Injective f):
    ∃A:Fin 3 → Fin 34,∃B:Fin 2 → Fin 34,
      Function.Injective (Sum.elim A B) ∧
      ∀a b,(f (A a)).val+8 ≤ (f (B b)).val ∧
        3*((f (B b)).val-(f (A a)).val) ≤ p := by
  classical
  let D:Nat:=p/3+1
  have positive:0 < D:=by dsimp [D];omega
  have div:=Nat.mod_add_div p 3
  have rem:=Nat.mod_lt p (by omega:0 < 3)
  have cover:p < 3*D:=by dsimp [D];omega
  let code:Fin 34 → Fin 3:=fun i=>⟨(f i).val/D,(Nat.div_lt_iff_lt_mul positive).2 (by have:=(f i).isLt;omega)⟩
  obtain ⟨h,large⟩:=fiber_twelve code
  obtain ⟨embedding⟩:Nonempty (Fin 12 ↪ {i:Fin 34 // code i=h}):=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using large)
  let chosen:Fin 12 → Fin (p+1):=fun r=>f (embedding r).val
  have chosenInj:Function.Injective chosen := by
    intro r s same
    apply embedding.injective
    exact Subtype.ext (injective same)
  let L:List (Fin (p+1)):=(List.ofFn chosen).insertionSort (· ≤ ·)
  have permutation:L.Perm (List.ofFn chosen):=List.perm_insertionSort (· ≤ ·) _
  have size:L.length=12:=by simp only [L,List.length_insertionSort,List.length_ofFn]
  have nd:L.Nodup:=permutation.nodup_iff.mpr (List.nodup_ofFn.mpr chosenInj)
  have sorted:L.SortedLT:=((List.pairwise_insertionSort (· ≤ ·) (List.ofFn chosen)).sortedLE).sortedLT_of_nodup nd
  let e:Fin 12 → Fin (p+1):=fun r=>L.get ⟨r.val,by rw [size];exact r.isLt⟩
  have increasing:StrictMono e := by
    intro r s less
    exact sorted.strictMono_get (show (⟨r.val,by rw [size];exact r.isLt⟩:Fin L.length) < ⟨s.val,by rw [size];exact s.isLt⟩ from less)
  have comesFrom (r:Fin 12):∃t:Fin 12,chosen t=e r := by
    have member:e r∈L:=List.get_mem L _
    have original:e r∈List.ofFn chosen:=permutation.mem_iff.mp member
    exact List.mem_ofFn.mp original
  let route:Fin 12 → Fin 34:=fun r=>(embedding (Classical.choose (comesFrom r))).val
  have realizes (r:Fin 12):f (route r)=e r:=Classical.choose_spec (comesFrom r)
  have routeInj:Function.Injective route := by
    intro r s same
    apply increasing.injective
    rw [←realizes,←realizes,same]
  have sameBlock (r:Fin 12):code (route r)=h:=(embedding (Classical.choose (comesFrom r))).property
  have ordered:StrictMono (fun r:Fin 12=>(f (route r)).val) := by
    intro r s less
    change (f (route r)).val < (f (route s)).val
    rw [realizes,realizes]
    exact increasing less
  let A:Fin 3 → Fin 34:=fun r=>route ⟨r.val,by have:=r.isLt;omega⟩
  let B:Fin 2 → Fin 34:=fun r=>route ⟨10+r.val,by have:=r.isLt;omega⟩
  refine ⟨A,B,?_,?_⟩
  · intro x y same
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have indices:=congrArg Fin.val (routeInj same)
        change a.val=b.val at indices
        exact congrArg Sum.inl (Fin.ext indices)
      | inr b =>
        have indices:=congrArg Fin.val (routeInj same)
        change a.val=10+b.val at indices
        have:=a.isLt
        omega
    | inr a =>
      cases y with
      | inl b =>
        have indices:=congrArg Fin.val (routeInj same)
        change 10+a.val=b.val at indices
        have:=b.isLt
        omega
      | inr b =>
        have indices:=congrArg Fin.val (routeInj same)
        change 10+a.val=10+b.val at indices
        exact congrArg Sum.inr (Fin.ext (by omega))
  · intro a b
    have left:=ordered.monotone (show (⟨a.val,by have:=a.isLt;omega⟩:Fin 12) ≤ 2 by change a.val ≤ 2;have:=a.isLt;omega)
    have right:=ordered.monotone (show (10:Fin 12) ≤ ⟨10+b.val,by have:=b.isLt;omega⟩ by change 10 ≤ 10+b.val;omega)
    change (f (A a)).val ≤ (f (route 2)).val at left
    change (f (route 10)).val ≤ (f (B b)).val at right
    have c2:=ordered (by decide : (2:Fin 12) < 3)
    change (f (route 2)).val < (f (route 3)).val at c2
    have c3:=ordered (by decide : (3:Fin 12) < 4)
    change (f (route 3)).val < (f (route 4)).val at c3
    have c4:=ordered (by decide : (4:Fin 12) < 5)
    change (f (route 4)).val < (f (route 5)).val at c4
    have c5:=ordered (by decide : (5:Fin 12) < 6)
    change (f (route 5)).val < (f (route 6)).val at c5
    have c6:=ordered (by decide : (6:Fin 12) < 7)
    change (f (route 6)).val < (f (route 7)).val at c6
    have c7:=ordered (by decide : (7:Fin 12) < 8)
    change (f (route 7)).val < (f (route 8)).val at c7
    have c8:=ordered (by decide : (8:Fin 12) < 9)
    change (f (route 8)).val < (f (route 9)).val at c8
    have c9:=ordered (by decide : (9:Fin 12) < 10)
    change (f (route 9)).val < (f (route 10)).val at c9
    have lower:(f (A a)).val+8 ≤ (f (B b)).val:=by omega
    refine ⟨lower,?_⟩
    have qa:=congrArg Fin.val (sameBlock ⟨a.val,by have:=a.isLt;omega⟩)
    have qb:=congrArg Fin.val (sameBlock ⟨10+b.val,by have:=b.isLt;omega⟩)
    change (f (A a)).val/D=h.val at qa
    change (f (B b)).val/D=h.val at qb
    have da:=Nat.mod_add_div (f (A a)).val D
    have db:=Nat.mod_add_div (f (B b)).val D
    have ra:=Nat.mod_lt (f (A a)).val positive
    have rb:=Nat.mod_lt (f (B b)).val positive
    rw [qa] at da
    rw [qb] at db
    have width:(f (B b)).val-(f (A a)).val ≤ p/3:=by dsimp only [D] at positive da db ra rb;omega
    exact (Nat.mul_le_mul_left 3 width).trans (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self p 3)

theorem select_two {p q:Nat} (f:Fin 34 → Fin (p+1)) (g:Fin 34 → Fin (q+1))
    (injectF:Function.Injective f) (injectG:Function.Injective g):
    ∃i j:Fin 34,(f i).val+8 ≤ (f j).val ∧ 3*((f j).val-(f i).val) ≤ p ∧
      ((g i).val+3 ≤ (g j).val ∨ (g j).val+3 ≤ (g i).val) := by
  obtain ⟨A,B,combined,spacing⟩:=separated_groups f injectF
  let position:Fin 3⊕Fin 2 → Nat:=fun z=>(g (Sum.elim A B z)).val
  have posInj:Function.Injective position := by
    intro x y same
    apply combined
    apply injectG
    exact Fin.ext same
  obtain ⟨a,b,far⟩:=(positionFact% Erdos556External.RoutePositionSelection.far_opposite) position posInj
  refine ⟨A a,B b,(spacing a b).1,(spacing a b).2,?_⟩
  exact far

#check select_two
#print axioms select_two
end Erdos556External.CoupledRoutePositions
