module
public meta import Lean.PrivateName
import all C13PurePentagonBudget

/-! Christian Hissibini, private. The five least deficient rows can be
retained with one distinguished row whose common-neighbor pool is wider. -/
namespace Erdos556External.C13FiveLeastDeficient

open RamseyC9 C13BipartiteDefects
open C13PurePentagonBudget (Paths)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "fiveLeastRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem count_good {V : Type} [DecidableEq V] (S : Finset V) (f : V→Nat) (bound D : Nat)
    (spend : (∑ x∈S,f x)≤D) (safe : D<(bound+1)*(S.card-4)) :
    5≤(S.filter (fun x=>f x≤bound)).card := by
  let good := S.filter (fun x=>f x≤bound)
  let bad := S \ good
  have subset : good⊆S := Finset.filter_subset _ _
  have fees : (∑ x∈bad,f x)≤∑ x∈S,f x := Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have lower := Finset.sum_le_sum (s:=bad) (f:=fun _=>bound+1) (g:=f) (fun x hx=>by
    obtain ⟨onS,notGood⟩ := Finset.mem_sdiff.mp hx
    have gt : ¬f x≤bound := fun h=>notGood (Finset.mem_filter.mpr ⟨onS,h⟩)
    omega)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at lower
  change 5≤good.card
  by_contra! few
  have count := Finset.card_sdiff_add_card_eq_card subset
  change bad.card+good.card=S.card at count
  have plenty : S.card-4≤bad.card := by omega
  have gap := Nat.mul_le_mul_left (bound+1) plenty
  rw [Nat.mul_comm (bound+1) bad.card] at gap
  change good.card<5 at few
  omega

private theorem favorite {V : Type} [DecidableEq V] (S : Finset V) (f : V→Nat) (bound D : Nat)
    (spend : (∑ x∈S,f x)≤D) (safe : D<(bound+1)*S.card) : ∃ x∈S,f x≤bound := by
  by_contra! none
  have cap := Finset.sum_le_sum (s:=S) (f:=fun _=>bound+1) (g:=f)
    (fun x hx=>by have h:=none x hx;omega)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at cap
  omega

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (D : Nat)
    (room : 5≤(side part c).card)
    (spend : (∑ x∈side part c,(defects G part c x).card)≤D)
    (room3 : 2*(D/((side part c).card-4))+3≤(side part (!c)).card)
    (room4 : D/((side part c).card-4)+D/(side part c).card+4≤(side part (!c)).card) :
    ∃ W : Finset (Fin n),W⊆side part c ∧ W.card=5 ∧ Paths G W := by
  classical
  let S := side part c
  have roomS : 5≤S.card := room
  let losses (x : Fin n) := (defects G part c x).card
  let v := D/(S.card-4)
  let u := D/S.card
  let good := S.filter (fun x=>losses x≤v)
  have small : u≤v := Nat.div_le_div_left (Nat.sub_le _ _) (by omega)
  have bounds (z : Nat) (positive : 0<z) : D<(D/z+1)*z := by
    exact (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  have enough : 5≤good.card := count_good S losses v D spend (bounds (S.card-4) (by omega))
  obtain ⟨z,zS,zFew⟩ := favorite S losses u D spend (bounds S.card (by omega))
  have onGood : z∈good := Finset.mem_filter.mpr ⟨zS,zFew.trans small⟩
  have enoughRest : 4≤(good.erase z).card := by rw [Finset.card_erase_of_mem onGood];omega
  obtain ⟨rest,rSub,rCard⟩ := Finset.exists_subset_card_eq enoughRest
  let W := insert z rest
  have fresh : z∉rest := fun h=>(Finset.mem_erase.mp (rSub h)).1 rfl
  have wCard : W.card=5 := Finset.card_insert_of_notMem fresh |>.trans (congrArg (·+1) rCard)
  have inside : W⊆good := by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|rest
    · exact eq.symm ▸ onGood
    exact (Finset.mem_erase.mp (rSub rest)).2
  have shore : W⊆S := inside.trans (Finset.filter_subset _ _)
  have row (x : Fin n) :
      G.degreeIn (sideList part (!c)) x+losses x=(side part (!c)).card :=
    (fiveLeastRow% Erdos556External.C13BipartiteDefects.row_total) G part c x
  change 2*v+3≤_ at room3
  change v+u+4≤_ at room4
  refine ⟨W,shore,wCard,C13EightEdgeShore.paths G part c W shore (by omega) ?_ ?_⟩
  · intro x hx y hy _
    have dx := (Finset.mem_filter.mp (inside hx)).2
    have dy := (Finset.mem_filter.mp (inside hy)).2
    have rx := row x
    have ry := row y
    omega
  refine .inr ⟨wCard,z,Finset.mem_insert_self _ _,?_⟩
  intro y hy _
  have dy := (Finset.mem_filter.mp (inside hy)).2
  have rz := row z
  have ry := row y
  omega

#print axioms paths
end Erdos556External.C13FiveLeastDeficient
