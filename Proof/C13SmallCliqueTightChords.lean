module
import all C13SmallCliqueChordCap

/-! Christian Hissibini, private. A checked split on the presence of
one chord sharpens the three shortest geometric packing bounds. -/
namespace Erdos556External.C13SmallCliqueTightChords

open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (threshold)
open C13SmallCliqueChordCap (crosses possible present pathSet)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private inductive Certificate where
  | cover : List (List Nat) → Certificate
  | split : Nat → Certificate → Certificate → Certificate

private def disallowed (t p x y : Nat) : Bool :=
  decide (x=y ∨ crosses t p x y ∨ crosses t p y x)

private def check (t p k : Nat) (A : List Nat) : Certificate→Bool
  | .cover G => decide (G.length ≤ k) &&
      (A.all (fun x=>G.any (fun g=>g.contains x))) &&
      (G.all (fun g=>g.all (fun x=>g.all (disallowed t p x))))
  | .split x absent present =>
      decide (1≤k) && check t p k (A.filter (fun y=>y != x)) absent &&
        check t p (k-1) (A.filter (fun y=>!disallowed t p x y)) present

private theorem sound (t p : Nat) (tree : Certificate) (k : Nat) (A : List Nat) (S : Finset Nat)
    (sub : ∀ x∈S,x∈A) (independent : ∀ x∈S,∀ y∈S,¬crosses t p x y)
    (checked : check t p k A tree=true) : S.card≤k := by
  classical
  induction tree generalizing k A S with
  | cover G =>
    obtain ⟨h,pair⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨budget,has⟩ := Bool.and_eq_true_iff.mp h
    let W (g : List Nat) := g.toFinset∩S
    have covers : S⊆G.toFinset.biUnion W := by
      intro x hx
      obtain ⟨g,hg,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp has x (sub x hx))
      exact Finset.mem_biUnion.mpr ⟨g,List.mem_toFinset.mpr hg,
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.contains_iff_mem.mp hit),hx⟩⟩
    have per (g : List Nat) (hg : g∈G.toFinset) : (W g).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨xg,xS⟩ := Finset.mem_inter.mp hx
      obtain ⟨yg,yS⟩ := Finset.mem_inter.mp hy
      have forG := List.all_eq_true.mp pair g (List.mem_toFinset.mp hg)
      have forX := List.all_eq_true.mp forG x (List.mem_toFinset.mp xg)
      have bad : x=y ∨ crosses t p x y ∨ crosses t p y x :=
        of_decide_eq_true (List.all_eq_true.mp forX y (List.mem_toFinset.mp yg))
      exact bad.resolve_right (fun h=>h.elim (independent x xS y yS) (independent y yS x xS))
    have count := (Finset.card_le_card covers).trans Finset.card_biUnion_le
    have bound := Finset.sum_le_sum (s:=G.toFinset) per
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
    exact count.trans (bound.trans ((List.toFinset_card_le G).trans (of_decide_eq_true budget)))
  | split x absent present ihAbsent ihPresent =>
    obtain ⟨h,withX⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨pos,without⟩ := Bool.and_eq_true_iff.mp h
    by_cases live : x∈S
    · let R := S.erase x
      have rSub : R⊆S := Finset.erase_subset _ _
      have fit (y : Nat) (hy : y∈R) : y∈A.filter (fun y=>!disallowed t p x y) := by
        have yS := rSub hy
        have diff := (Finset.mem_erase.mp hy).1
        have bad : ¬(x=y ∨ crosses t p x y ∨ crosses t p y x) := by
          rintro (eq|left|right)
          · exact diff eq.symm
          · exact independent x live y yS left
          exact independent y yS x live right
        exact List.mem_filter.mpr ⟨sub y yS,by simp [disallowed,bad]⟩
      have count := ihPresent (k-1) _ R fit
        (fun u hu v hv=>independent u (rSub hu) v (rSub hv)) withX
      have balance : R.card+1=S.card := Finset.card_erase_add_one live
      have positive : 1≤k := of_decide_eq_true pos
      omega
    exact ihAbsent k _ S (fun y hy=>List.mem_filter.mpr
      ⟨sub y hy,by have diff : y≠x := fun h=>live (h ▸ hy);simp [diff]⟩) independent without

private def choices (t : Nat) := (List.range 64).filter (possible t)

private def nineEleven : Certificate :=
(.split 26 (.split 19 (.split 27 (.split 18 (.split 35 (.split 34 (.split 25 (.split 17 (.split 28 (.cover [[56,42],[49],[21,7],[14,20],[48,33],[41],[13],[6,12],[40],[5,11],[32,9],[4,10],[24,1],[3,8],[16,2],[0]]) (.cover [[7,21],[6,20],[12],[4,10],[11,16],[3,9],[2,8],[49],[41,56],[1,24],[48],[40],[32],[0]])) (.cover [[0],[8],[16,1],[24,9],[48,33],[56,41],[49],[10,4],[42,28],[20,5],[13,7],[21,6],[14]])) (.cover [[56,42],[49],[41],[33,28],[32,17],[24,9],[21,7],[16,1],[14],[13],[12,6],[8,3],[5],[4],[0]])) (.cover [[56,42],[41],[33,10],[32,17],[25,2],[24,9],[21,7],[16,1],[14],[13],[12,6],[8,3],[5],[4],[0]])) (.cover [[56,42],[28,14],[7,13],[48,34],[6,11],[33,10],[5],[32,17],[25,2],[4,9],[24,1],[3,8],[16],[0]])) (.cover [[0],[1,16],[2,8],[5,10],[6,11],[7,21],[9],[14,20],[17,40],[25,48],[28,34],[35,49],[42,56]])) (.cover [[0],[1,16],[2,8],[3,9],[5,10],[6,11],[7],[14,20],[17,40],[18,24],[25,48],[28,34],[35,49],[56]])) (.cover [[56,41],[49,35],[48],[40,17],[32,27],[28],[21,7],[20,6],[18,12],[16,11],[10],[9,3],[8,2],[1],[0]])) (.cover [[0],[1,16],[2,8],[4,9],[5,10],[6],[7,13],[14,19],[17],[18,24],[25,48],[27,33],[28,34],[35],[42,56]]))
private def nineTwelve : Certificate :=
(.split 27 (.split 26 (.split 19 (.split 18 (.split 34 (.split 25 (.split 35 (.split 17 (.cover [[0],[49],[40,9],[13,7],[14,20],[21,6],[48,42],[1,32],[3,8],[4,10],[12,16],[41,56],[2,24],[5,11],[33,28]]) (.cover [[56,42],[49],[41,28],[33,20],[24,10],[21,7],[16,1],[14],[9,5],[8],[6],[0]])) (.cover [[56,42],[28,14],[7,11],[6,10],[33,2],[5,9],[32,17],[24,1],[3,16],[8],[0]])) (.cover [[49,35],[42,28],[41],[33],[32,17],[24,9],[16,1],[14],[13,7],[8,4],[6],[5],[0]])) (.cover [[42],[41,35],[33,10],[32,17],[25,2],[24,9],[16,1],[14],[13,7],[8,4],[6],[5],[0]])) (.cover [[56,42],[48,34],[25,10],[16,1],[35,20],[17,11],[8,2],[9],[0],[28,6],[21,7]])) (.cover [[56],[49,35],[48,17],[40,18],[28],[21,7],[20],[16,12],[11],[10],[9,3],[8,2],[1],[0]])) (.cover [[56,42],[35],[34,28],[33,19],[25,10],[24,18],[17,2],[16,1],[14],[9,5],[8],[7],[6],[0]])) (.cover [[56,34],[48,35],[28,6],[26,20],[25,19],[24,18],[17,11],[16,10],[9,3],[8,2],[7],[1],[0]]))
private def eightEleven : Certificate :=
(.split 26 (.split 19 (.split 18 (.split 17 (.split 10 (.split 27 (.split 25 (.cover [[0],[13],[41],[4,8],[32,1],[40,9],[48,33],[5,20],[6,12],[2,16],[3,34],[24,11]]) (.cover [[41],[34],[33],[32,9],[24,1],[16],[13],[8,4],[6],[5],[0]])) (.cover [[0],[1,16],[2,8],[3,9],[6,11],[20,24],[25,48],[34]])) (.cover [[48,34],[40,27],[20],[13],[12],[11],[9,3],[8,2],[1],[0]])) (.cover [[41,27],[34,20],[33,10],[25],[24,9],[16,1],[8],[6],[5],[0]])) (.cover [[0],[1,16],[2,8],[6,10],[9],[11,17],[20,25],[27],[34,48]])) (.cover [[48,17],[40,27],[20],[18,12],[16,11],[10],[9,3],[8,2],[1],[0]])) (.cover [[34,19],[33,27],[25,10],[24,18],[17,2],[16,1],[9,5],[8],[6],[0]]))

def cap (a : Fin 3) (q : Fin 12) : Nat :=
  if a=0 ∧ q=0 then 16 else if a=0 ∧ q=1 then 15 else if a=1 ∧ q=0 then 12
  else C13SmallCliqueChordCap.cap a q

private theorem certificate {n t p k : Nat} {G : RamseyC12.Graph n}
    (T : Triangular G) (tEq : threshold T.a=t) (pEq : T.route.length=p)
    (tree : Certificate) (pass : check t p k (choices t) tree=true) :
    G.edgeCountIn (pathSet T).toList≤T.route.length+k := by
  apply C13SmallCliqueChordCap.paidWith
  apply sound t p tree k (choices t)
  · intro x hx
    obtain ⟨range,fit,_⟩ := Finset.mem_filter.mp hx
    rw [tEq] at fit
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Finset.mem_range.mp range),fit⟩
  · intro x hx y hy hit
    rw [←tEq,←pEq] at hit
    exact C13SmallCliqueChordCap.compatible T hx hy hit
  exact pass

theorem paid {n : Nat} {G : RamseyC12.Graph n} (T : Triangular G) (q : Fin 12)
    (length : q.val+11=T.route.length) : G.edgeCountIn (pathSet T).toList≤T.route.length+cap T.a q := by
  unfold cap
  split
  · rename_i pick
    rw [pick.2] at length
    exact certificate (t:=9) (p:=11) (k:=16) T (by rw [pick.1];decide +kernel) length.symm nineEleven (by decide +kernel)
  split
  · rename_i pick
    rw [pick.2] at length
    exact certificate (t:=9) (p:=12) (k:=15) T (by rw [pick.1];decide +kernel) length.symm nineTwelve (by decide +kernel)
  split
  · rename_i pick
    rw [pick.2] at length
    exact certificate (t:=8) (p:=11) (k:=12) T (by rw [pick.1];decide +kernel) length.symm eightEleven (by decide +kernel)
  exact C13SmallCliqueChordCap.paid T q length

#print axioms paid
end Erdos556External.C13SmallCliqueTightChords
