module
public meta import Lean.PrivateName
import all C13PentagonEightContacts
import all C13TerminalEvenRoutes
import Mathlib.Logic.Equiv.Fin.Basic

/-! Christian Hissibini, private. Recruit eight-edge paths on an actual cut
from four pools of fresh common neighbors. -/
namespace Erdos556External.C13EightEdgeShore

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open Erdos556
set_option autoImplicit false
set_option maxRecDepth 16384

macro "allocatedPath%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalEvenRoutes name.getId))

private theorem allocate {V : Type} [DecidableEq V] (F : Fin 4→Finset V)
    (usual : ∀ i,3≤(F i).card) (large : ∃ i,4≤(F i).card) :
    ∃ b : Fin 4→V,Function.Injective b ∧ ∀ i,b i∈F i := by
  obtain ⟨largeIndex,wide⟩ := large
  let swap := Equiv.swap (Fin.last 3) largeIndex
  let small (i : Fin 3) : Finset V := F (swap i.castSucc)
  obtain ⟨u,once,chosen⟩ := DistinctRepresentatives.select 3 (fun i=>(small i).toList)
    (fun i=>(small i).nodup_toList) (fun i=>by simpa using usual (swap i.castSucc))
  let used : Finset V := Finset.univ.image u
  have usedCard : used.card=3 := by
    rw [Finset.card_image_of_injective _ once,Finset.card_univ,Fintype.card_fin]
  obtain ⟨last,lastMem⟩ : (F largeIndex \ used).Nonempty := by
    apply Finset.card_pos.mp
    have bound := Finset.card_le_card
      (show (F largeIndex ∩ used)⊆used from Finset.inter_subset_right)
    have eq := Finset.card_sdiff_add_card_inter (F largeIndex) used
    omega
  obtain ⟨belongs,fresh⟩ := Finset.mem_sdiff.mp lastMem
  let list : Fin 4→V := Fin.snoc (α:=fun _=>V) u last
  have injective : Function.Injective list := by
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => intro _; rfl
      | cast k =>
        intro eq
        have eq' : last=u k := by simpa only [list,Fin.snoc_last,Fin.snoc_castSucc] using eq
        exact (fresh (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq'.symm⟩)).elim
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        intro eq
        have eq' : u a=last := by simpa only [list,Fin.snoc_last,Fin.snoc_castSucc] using eq
        exact (fresh (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,eq'⟩)).elim
      | cast k =>
        intro eq
        exact congrArg Fin.castSucc (once (by simpa only [list,Fin.snoc_castSucc] using eq))
  have served (i : Fin 4) : list i∈F (swap i) := by
    induction i using Fin.lastCases with
    | last =>
      rw [show swap (Fin.last 3)=largeIndex from Equiv.swap_apply_left _ _]
      simpa only [list,Fin.snoc_last] using belongs
    | cast j => simpa only [list,Fin.snoc_castSucc,small] using Finset.mem_toList.mp (chosen j)
  exact ⟨list ∘ swap.symm,injective.comp swap.symm.injective,
    fun i=>by simpa [Function.comp_def] using served (swap.symm i)⟩

private theorem enumerate {V : Type} [DecidableEq V] (W : Finset V) (room : 5≤W.card)
    {x y : V} (hx : x∈W) (hy : y∈W) (ne : x≠y) :
    ∃ a : Fin 5→V,Function.Injective a ∧ (∀ i,a i∈W) ∧ a 0=x ∧ a 4=y := by
  let endpoints (i : Fin 5) : Option V := if i=0 then some x else if i=4 then some y else none
  have one (i j : Fin 5) (v : V) (hi : endpoints i=some v) (hj : endpoints j=some v) : i=j := by
    by_cases i0 : i=0 <;> by_cases j0 : j=0 <;> by_cases i4 : i=4 <;> by_cases j4 : j=4 <;>
      simp_all [endpoints]
  have inside (i : Fin 5) (v : V) (h : endpoints i=some v) : v∈W.toList := by
    by_cases i0 : i=0
    · simp [endpoints,i0] at h
      simpa [←h] using hx
    by_cases i4 : i=4
    · simp [endpoints,i0,i4] at h
      simpa [←h] using hy
    simp [endpoints,i0,i4] at h
  obtain ⟨a,once,mem,fixed⟩ := DistinctRepresentatives.selectWithFixed 5 (fun _=>W.toList)
    endpoints (fun _=>W.nodup_toList) one inside (fun _ _=>by simpa using room)
  exact ⟨a,once,fun i=>Finset.mem_toList.mp (mem i),fixed 0 x (by simp [endpoints]),
    fixed 4 y (by simp [endpoints])⟩

theorem common {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (x y : Fin n) :
    (side part (!c)).card+((neighbors G part c x)∩(neighbors G part c y)).card≥
    G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) y := by
  classical
  let X := neighbors G part c x
  let Y := neighbors G part c y
  have fits : X∪Y⊆side part (!c) := by
    intro z hz
    rcases Finset.mem_union.mp hz with left | right
    · exact (neighbors_spec.mp left).1
    exact (neighbors_spec.mp right).1
  have cap := Finset.card_le_card fits
  have union := Finset.card_union_add_card_inter X Y
  rw [neighbors_card G part c x,neighbors_card G part c y] at union
  change _+ (X∩Y).card≥_
  omega

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool) (W : Finset (Fin n))
    (shore : W⊆side part c) (room : 5≤W.card)
    (usual : ∀ x∈W,∀ y∈W,x≠y →
      (side part (!c)).card+3≤G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) y)
    (wide : (∀ x∈W,∀ y∈W,x≠y →
      (side part (!c)).card+4≤G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) y) ∨
      W.card=5 ∧ ∃ z∈W,∀ y∈W,z≠y →
        (side part (!c)).card+4≤G.degreeIn (sideList part (!c)) z+G.degreeIn (sideList part (!c)) y) :
    ∀ x∈W,∀ y∈W,x≠y → Nonempty (G.SimplePath 8 x y) := by
  classical
  intro x hx y hy ne
  obtain ⟨a,once,inside,first,last⟩ := enumerate W room hx hy ne
  let F (i : Fin 4) := neighbors G part c (a i.castSucc)∩neighbors G part c (a i.succ)
  have distinct (i : Fin 4) : a i.castSucc≠a i.succ := by
    intro eq
    have labels := congrArg Fin.val (once eq)
    change i.val=i.val+1 at labels
    omega
  have budget (i : Fin 4) (k : Nat)
      (h : (side part (!c)).card+k≤G.degreeIn (sideList part (!c)) (a i.castSucc)+
        G.degreeIn (sideList part (!c)) (a i.succ)) : k≤(F i).card := by
    have value := common G part c (a i.castSucc) (a i.succ)
    change _+(F i).card≥_ at value
    omega
  have small (i : Fin 4) : 3≤(F i).card :=
    budget i 3 (usual _ (inside _) _ (inside _) (distinct i))
  have large : ∃ i,4≤(F i).card := by
    rcases wide with all|⟨count,z,hz,good⟩
    · exact ⟨0,budget 0 4 (all _ (inside _) _ (inside _) (distinct 0))⟩
    have exactImage : Finset.univ.image a=W := Finset.eq_of_subset_of_card_le
      (by intro u hu; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu;exact inside i)
      (by rw [Finset.card_image_of_injective _ once,Finset.card_univ,Fintype.card_fin,count])
    have hit : z∈Finset.univ.image a := exactImage.symm ▸ hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hit
    induction j using Fin.lastCases with
    | last =>
      refine ⟨Fin.last 3,budget (Fin.last 3) 4 ?_⟩
      have lastAt : (Fin.last 3).succ=Fin.last 4 := rfl
      have b := good (a (Fin.last 3).castSucc) (inside _)
        (fun eq=>(distinct (Fin.last 3)).symm (by rwa [lastAt]))
      rw [←lastAt] at b
      omega
    | cast i => exact ⟨i,budget i 4 (good _ (inside _) (distinct i))⟩
  obtain ⟨b,unique,select⟩ := allocate F small large
  have opposite (i : Fin 4) : b i∈side part (!c) :=
    (neighbors_spec.mp (Finset.mem_inter.mp (select i)).1).1
  have edges (i : Fin 4) : G.Adj (a i.castSucc) (b i) ∧ G.Adj (b i) (a i.succ) := by
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp (select i)
    exact ⟨(neighbors_spec.mp hx).2,G.symmetric (neighbors_spec.mp hy).2⟩
  have path := (allocatedPath% Erdos556External.C13TerminalEvenRoutes.allocated)
    G part c a once (fun i=>shore (inside i)) b unique opposite edges
  exact ⟨first ▸ last ▸ path⟩

#print axioms paths
end Erdos556External.C13EightEdgeShore
