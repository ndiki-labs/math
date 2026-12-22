module
import all Erdos556External.BipartitePackingEnds

/-! Christian Hissibini. Reverse every packed path and exchange the
bipartition. The actual support and optimal order profile are preserved. -/
namespace Erdos556External.BipartitePackingFlip

open SimpleGraph Erdos556.OddWindows BipartiteMaximumPathPacking
open BipartitePackingResidue BipartitePackingEnds
open BipartiteGRSReduction (population)
open BipartiteDisconnectedGRS (Part)
set_option autoImplicit false
universe u

abbrev swapSide {V : Type u} (side : V → Bool) : V → Bool := fun x => !(side x)

def reverse {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : PairedPath G (swapSide side) where
  pairs := P.pairs
  positive := P.positive
  path :=
    { vertex := fun i => P.path.vertex i.rev
      injective := fun _ _ same => Fin.rev_injective (P.path.injective same)
      step := by
        intro t
        have ht := t.isLt
        have rev := (P.path.step ⟨2*P.pairs-1-(t.val+1),by omega⟩).symm
        have adjacent : 2*P.pairs-1-(t.val+1)+1=2*P.pairs-1-t.val := by omega
        have left : (⟨t.val,by omega⟩ : Fin (2*P.pairs)).rev =
            ⟨2*P.pairs-1-t.val,by omega⟩ := by
          apply Fin.ext
          change 2*P.pairs-(t.val+1)=2*P.pairs-1-t.val
          omega
        have right : (⟨t.val+1,by omega⟩ : Fin (2*P.pairs)).rev =
            ⟨2*P.pairs-1-(t.val+1),by omega⟩ := by
          apply Fin.ext
          change 2*P.pairs-(t.val+1+1)=2*P.pairs-1-(t.val+1)
          omega
        rw [left,right]
        simpa only [adjacent] using rev }
  phase := by
    intro i
    have hi := i.isLt
    have origin := P.phase i.rev
    change (!(side (P.path.vertex i.rev)))=decide (i.val%2=1)
    rw [origin]
    have value : i.rev.val=2*P.pairs-1-i.val := by
      change 2*P.pairs-(i.val+1)=2*P.pairs-1-i.val
      omega
    rw [value]
    by_cases odd : i.val%2=1
    · have even : (2*P.pairs-1-i.val)%2=0 := by omega
      simp [odd,even]
    · have odd' : (2*P.pairs-1-i.val)%2=1 := by omega
      simp [odd,odd']

private theorem reverse_support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : (reverse P).support.Perm P.support := by
  apply (List.perm_ext_iff_of_nodup (reverse P).support_nodup P.support_nodup).2
  intro v
  constructor
  · intro member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 member
    exact List.mem_ofFn.2 ⟨i.rev,rfl⟩
  · intro member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 member
    exact List.mem_ofFn.2 ⟨i.rev,congrArg P.path.vertex (Fin.rev_rev i)⟩

private theorem reverse_paths {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (paths : List (PairedPath G side)) : (supports (paths.map reverse)).Perm (supports paths) := by
  induction paths with
  | nil => exact List.Perm.nil
  | cons P ps ih => exact (reverse_support P).append ih

def flipPacking {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) : Packing G (swapSide side) :=
  ⟨P.paths.map reverse,(reverse_paths P.paths).nodup_iff.2 P.disjoint⟩

private theorem profile_preserved {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G side) : (flipPacking P).sizes=P.sizes := by
  simp only [Packing.sizes,flipPacking,List.map_map] <;> rfl

private theorem transport_profile {V : Type u} {G : SimpleGraph V} {a b : V → Bool}
    (same : a=b) (P : Packing G a) : (same ▸ P : Packing G b).sizes=P.sizes := by
  subst b
  rfl

private def back {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G (swapSide side)) : Packing G side :=
  (show swapSide (swapSide side)=side by funext v;simp) ▸ flipPacking P

private theorem back_profile {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : Packing G (swapSide side)) : (back P).sizes=P.sizes :=
  (transport_profile _ (flipPacking P)).trans (profile_preserved P)

def flipBest {V : Type u} {G : SimpleGraph V} {side : V → Bool} (best : Best G side) :
    Best G (swapSide side) where
  current := flipPacking best.current
  covering := by
    intro Q
    have cap := best.covering (back Q)
    have a : (back Q).total=Q.total := congrArg List.sum (back_profile Q)
    have b : (flipPacking best.current).total=best.current.total :=
      congrArg List.sum (profile_preserved best.current)
    rw [a] at cap
    rw [b]
    exact cap
  first_change := by
    intro Q pre oldTail newTail old next tie a b
    have profiles : (back Q).sizes=Q.sizes := back_profile Q
    have totals : (back Q).total=Q.total := congrArg List.sum profiles
    have original : (flipPacking best.current).sizes=best.current.sizes := profile_preserved best.current
    have count : (flipPacking best.current).total=best.current.total := congrArg List.sum original
    exact best.first_change (back Q) pre oldTail newTail old next
      (totals.trans (tie.trans count)) (original.symm.trans a) (profiles.trans b)

theorem flipped_front {V : Type u} {G : SimpleGraph V} {side : V → Bool} (best : Best G side)
    (front : FrontContact best true) : FrontContact (flipBest best) false := by
  obtain ⟨P,tail,profile,y,fresh,edge⟩ := front
  have same : (flipBest best).current.paths=reverse P::tail.map reverse := by
    change best.current.paths.map reverse=_
    rw [profile,List.map_cons]
  have retained : (supports (flipBest best).current.paths).Perm (supports best.current.paths) :=
    reverse_paths best.current.paths
  have firstAt : first (reverse P)=last P := by
    apply congrArg P.path.vertex
    exact Fin.ext (by simp [Fin.rev])
  exact ⟨reverse P,tail.map reverse,same,y,fun h => fresh (retained.mem_iff.1 h),by
    change G.Adj (first (reverse P)) y
    rw [firstAt]
    exact edge⟩

theorem population_swap {V : Type u} (side : V → Bool) (b : Bool) :
    population (swapSide side) b=population side (!b) := by
  let paired : Part (swapSide side) b ≃ Part side (!b) :=
    { toFun := fun x => ⟨x.val,by have h := congrArg Bool.not x.property;simpa using h⟩
      invFun := fun x => ⟨x.val,by have h := congrArg Bool.not x.property;simpa using h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr paired

#check flipped_front
#print axioms flipped_front
#check population_swap
#print axioms population_swap

end Erdos556External.BipartitePackingFlip
