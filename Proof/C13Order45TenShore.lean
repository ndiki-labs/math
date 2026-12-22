module
public meta import Lean.PrivateName
import all C13FiveLeastDeficient

/-! Christian Hissibini, private. Reopen the four retained vertices of
a 10 by 10 terminal cut using one actual weak row. -/
namespace Erdos556External.C13Order45TenShore

open RamseyC9 C13BipartiteDefects C13TerminalMarking
open C13PurePentagonBudget (Paths)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "tenShoreRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "tenFavorite%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13FiveLeastDeficient name.getId))

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (sideA : (side part c).card=10) (sideB : (side part (!c)).card=10)
    (discarded : (weak G part c 7).card=6)
    (spend : (∑ x∈side part c,(defects G part c x).card)≤27) :
    ∃ W : Finset (Fin n),W⊆side part c ∧ W.card=4 ∧ Paths G W := by
  classical
  let B := weak G part c 7
  let W := retained G part c 7
  let loss (x : Fin n) := (defects G part c x).card
  have wCard : W.card=4 := by
    change (retained G part c 7).card=4
    rw [retained_card,sideA,discarded]
  have wSub : W⊆side part c := Finset.filter_subset _ _
  have bSub : B⊆side part c := Finset.filter_subset _ _
  have apart : Disjoint B W := Finset.disjoint_left.mpr (by
    intro x hb hw
    exact Nat.not_lt_of_ge (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hb).2)
  have complete : B∪W=side part c := by
    ext x
    by_cases low : G.degreeIn (sideList part (!c)) x<7
    · simp [B,W,weak,retained,low,Nat.not_le_of_lt low]
    simp [B,W,weak,retained,low,Nat.le_of_not_gt low]
  have row (x : Fin n) : G.degreeIn (sideList part (!c)) x+loss x=10 := by
    have h := (tenShoreRow% Erdos556External.C13BipartiteDefects.row_total) G part c x
    rwa [sideB] at h
  have weakPay := Finset.sum_le_sum (s:=B) (f:=fun _=>(4 : Nat)) (g:=loss) (fun x hx=>by
    have low := (Finset.mem_filter.mp hx).2
    have exact := row x
    omega)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at weakPay
  change B.card=6 at discarded
  rw [discarded] at weakPay
  change (∑ x∈side part c,loss x)≤27 at spend
  rw [←complete,Finset.sum_union apart] at spend
  have few : (∑ x∈W,loss x)≤3 := by omega
  have weakFew : (∑ x∈B,loss x)≤27 := by omega
  obtain ⟨extra,extraAt,extraLoss⟩ :=
    (tenFavorite% Erdos556External.C13FiveLeastDeficient.favorite) B loss 4 27 weakFew (by omega)
  obtain ⟨anchor,anchorAt,anchorLoss⟩ :=
    (tenFavorite% Erdos556External.C13FiveLeastDeficient.favorite) W loss 0 3 few (by omega)
  let C := insert extra W
  have clean : extra∉W := fun hw=>Finset.disjoint_left.mp apart extraAt hw
  have cCard : C.card=5 := by change (insert extra W).card=5;rw [Finset.card_insert_of_notMem clean,wCard]
  have cSub : C⊆side part c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|rest
    · exact eq.symm ▸ bSub extraAt
    exact wSub rest
  have kept (x : Fin n) (hx : x∈W) : 7≤G.degreeIn (sideList part (!c)) x :=
    (Finset.mem_filter.mp hx).2
  have extraDegree : 6≤G.degreeIn (sideList part (!c)) extra := by have h:=row extra;omega
  have anchorDegree : G.degreeIn (sideList part (!c)) anchor=10 := by have h:=row anchor;omega
  have degree (x : Fin n) (hx : x∈C) : 6≤G.degreeIn (sideList part (!c)) x := by
    rcases Finset.mem_insert.mp hx with eq|hw
    · exact eq.symm ▸ extraDegree
    exact (by decide : 6≤7).trans (kept x hw)
  have usual (x : Fin n) (hx : x∈C) (y : Fin n) (hy : y∈C) (ne : x≠y) :
      (side part (!c)).card+3≤G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) y := by
    rcases Finset.mem_insert.mp hx with eqx|hw
    · rcases Finset.mem_insert.mp hy with eqy|hy'
      · exact (ne (eqx.trans eqy.symm)).elim
      have dy := kept y hy'
      rw [eqx]
      omega
    have dx := kept x hw
    have dy := degree y hy
    omega
  have wide (x : Fin n) (hx : x∈C) (_ : anchor≠x) :
      (side part (!c)).card+4≤G.degreeIn (sideList part (!c)) anchor+G.degreeIn (sideList part (!c)) x := by
    have h := degree x hx
    omega
  have full := C13EightEdgeShore.paths G part c C cSub (by omega) usual
    (.inr ⟨cCard,anchor,Finset.mem_insert_of_mem anchorAt,wide⟩)
  exact ⟨W,wSub,wCard,fun x hx y hy ne=>full x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) ne⟩

#print axioms paths
end Erdos556External.C13Order45TenShore
