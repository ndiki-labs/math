module
public meta import Lean.PrivateName
import all C13PurePentagonBudget

/-! Christian Hissibini, private. The last two order-44 terminal shore
profiles recruit paths using the actual missing-edge budget. -/
namespace Erdos556External.C13Order44ExceptionalShore

open RamseyC9 C13BipartiteDefects C13TerminalMarking
open C13PurePentagonBudget (Paths)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "shoreRows%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem five {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (left : (side part c).card=9) (right : (side part (!c)).card=10)
    (low : (weak G part c 7).card=5) (debt : (∑ x∈side part c,(defects G part c x).card)≤20) :
    ∃ W : Finset (Fin n),W⊆side part c ∧ W.card=4 ∧ Paths G W := by
  classical
  let A := weak G part c 7
  let W := retained G part c 7
  have hA : A.card=5 := low
  have hW : W.card=4 := by
    change (retained G part c 7).card=4
    rw [retained_card,left,low]
  let deposit (x : Fin n) : Nat := if x∈A then 4 else 0
  have baseline : (∑ x∈side part c,deposit x)=20 := by
    have equals : (side part c).filter (fun x=>x∈A)=A := by
      ext x
      have aSub : A⊆side part c := Finset.filter_subset _ _
      exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨aSub h,h⟩⟩
    rw [show (∑ x∈side part c,deposit x)=(∑ x∈(side part c).filter (fun x=>x∈A),(4 : Nat))
      from (Finset.sum_filter _ _).symm]
    simp [equals,hA]
  have rowMin (x : Fin n) (hx : x∈side part c) : deposit x≤(defects G part c x).card := by
    by_cases h : x∈A
    · have few := (Finset.mem_filter.mp h).2
      have eq := (shoreRows% Erdos556External.C13BipartiteDefects.row_total) G part c x
      simp only [deposit,ite_eq_left h]
      omega
    simp [deposit,h]
  have exactDefect (x : Fin n) (hx : x∈side part c) : (defects G part c x).card=deposit x := by
    have rest := Finset.sum_le_sum (s:=(side part c).erase x) (fun y hy=>rowMin y (Finset.mem_erase.mp hy).2)
    have h := Finset.sum_erase_add (side part c) deposit hx
    have j := Finset.sum_erase_add (side part c) (fun y=>(defects G part c y).card) hx
    have lo := rowMin x hx
    omega
  have wSub : W⊆side part c := Finset.filter_subset _ _
  have full (x : Fin n) (hx : x∈W) : G.degreeIn (sideList part (!c)) x=10 := by
    have notA : x∉A := fun conflict=>
      Nat.not_lt_of_ge (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp conflict).2
    have d := exactDefect x (wSub hx)
    rw [show deposit x=0 by simp [deposit,notA]] at d
    have eq := (shoreRows% Erdos556External.C13BipartiteDefects.row_total) G part c x
    omega
  obtain ⟨extra,extraMem⟩ := Finset.card_pos.mp (by omega : 0<A.card)
  have extraSide := (Finset.mem_filter.mp extraMem).1
  have extraDegree : G.degreeIn (sideList part (!c)) extra=6 := by
    have d := exactDefect extra extraSide
    rw [show deposit extra=4 by simp [deposit,extraMem]] at d
    have eq := (shoreRows% Erdos556External.C13BipartiteDefects.row_total) G part c extra
    omega
  have fresh : extra∉W := fun conflict=>
    Nat.not_lt_of_ge (Finset.mem_filter.mp conflict).2 (Finset.mem_filter.mp extraMem).2
  let P := insert extra W
  have pSub : P⊆side part c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with equal|hx
    · exact equal.symm ▸ extraSide
    exact wSub hx
  have pCard : P.card=5 := by
    change (insert extra W).card=5
    rw [Finset.card_insert_of_notMem fresh,hW]
  have degrees (x : Fin n) (hx : x∈P) : G.degreeIn (sideList part (!c)) x=10 ∨ x=extra := by
    rcases Finset.mem_insert.mp hx with eq|hw
    · exact .inr eq
    exact .inl (full x hw)
  have reserve (x : Fin n) (hx : x∈P) (y : Fin n) (hy : y∈P) (ne : x≠y) :
      (side part (!c)).card+4≤G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) y := by
    rcases degrees x hx with dx|eqX <;> rcases degrees y hy with dy|eqY
    · omega
    · rw [eqY]
      omega
    · rw [eqX]
      omega
    exact (ne (eqX.trans eqY.symm)).elim
  have paths := C13EightEdgeShore.paths G part c P pSub (by omega)
    (fun x hx y hy ne=>(by have h:=reserve x hx y hy ne;omega)) (.inl reserve)
  exact ⟨W,wSub,hW,fun x hx y hy ne=>
    paths x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) ne⟩

theorem six {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (left : (side part c).card=7) (right : (side part (!c)).card=7)
    (debt : (∑ x∈side part c,(defects G part c x).card)≤8) :
    ∃ W : Finset (Fin n),W⊆side part c ∧ W.card=5 ∧ Paths G W := by
  classical
  let good := (side part c).filter (fun x=>(defects G part c x).card≤2)
  let bad := (side part c) \ good
  have gSub : good⊆side part c := Finset.filter_subset _ _
  have debtBad := Finset.sum_le_sum_of_subset (f:=fun x=>(defects G part c x).card)
    (Finset.sdiff_subset : bad⊆side part c)
  have pay := Finset.sum_le_sum (s:=bad) (g:=fun x=>(defects G part c x).card)
    (f:=fun _=>(3 : Nat)) (by
      intro x hx
      obtain ⟨onSide,offGood⟩ := Finset.mem_sdiff.mp hx
      have exceeds : ¬(defects G part c x).card≤2 := fun h=>offGood (Finset.mem_filter.mpr ⟨onSide,h⟩)
      omega)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at pay
  change (∑ x∈bad,(defects G part c x).card)≤_ at debtBad
  have enough : 5≤good.card := by
    have count := Finset.card_sdiff_add_card_eq_card gSub
    change bad.card+good.card=(side part c).card at count
    omega
  have favorite : ∃ x∈side part c,(defects G part c x).card≤1 := by
    by_contra! none
    have sum := Finset.sum_le_sum (s:=side part c) (f:=fun _=>(2 : Nat))
      (g:=fun x=>(defects G part c x).card) (fun _ hx=>by have h:=none _ hx;omega)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at sum
    omega
  obtain ⟨z,onSide,zLoss⟩ := favorite
  have zg : z∈good := Finset.mem_filter.mpr ⟨onSide,by omega⟩
  have available : 4≤(good.erase z).card := by
    rw [Finset.card_erase_of_mem zg]
    omega
  obtain ⟨P,availableP,pCard⟩ := Finset.exists_subset_card_eq available
  let W := insert z P
  have zFresh : z∉P := fun h=>(Finset.mem_erase.mp (availableP h)).1 rfl
  have wCard : W.card=5 := by
    change (insert z P).card=5
    rw [Finset.card_insert_of_notMem zFresh,pCard]
  have connected : W⊆good := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|old
    · exact eq.symm ▸ zg
    exact (Finset.mem_erase.mp (availableP old)).2
  have degree (x : Fin n) (hx : x∈W) : 5≤G.degreeIn (sideList part (!c)) x := by
    have d := (Finset.mem_filter.mp (connected hx)).2
    have row := (shoreRows% Erdos556External.C13BipartiteDefects.row_total) G part c x
    omega
  have high : 6≤G.degreeIn (sideList part (!c)) z := by
    have row := (shoreRows% Erdos556External.C13BipartiteDefects.row_total) G part c z
    omega
  have within := connected.trans gSub
  refine ⟨W,within,wCard,C13EightEdgeShore.paths G part c W within (by omega) ?_ ?_⟩
  · intro x hx y hy _
    have dx := degree x hx
    have dy := degree y hy
    omega
  refine .inr ⟨wCard,z,Finset.mem_insert_self _ _,?_⟩
  intro y hy _
  have dy := degree y hy
  omega

#print axioms five
#print axioms six
end Erdos556External.C13Order44ExceptionalShore
