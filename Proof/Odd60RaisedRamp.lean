module
import all Odd60Ramp

/-! Raise only the degree test at order 4m+1. The cumulative cap gains
two edges for m=60 and one for m=61 through the subsequent orders. -/
namespace Erdos556External.Odd60RaisedRamp

open Erdos556 RamseyC9
set_option autoImplicit false

def bump (m : Nat) : Nat := if m=60 then 2 else 1

def minimumDegree (m s : Nat) : Nat :=
  Odd60Ramp.minimumDegree m s+(if s=4*m+1 then bump m else 0)

def ceiling (m s : Nat) : Nat :=
  Odd60Ramp.ceiling m s+(if 4*m+1≤s then bump m else 0)

theorem before_raise (m s : Nat) (small : s<4*m+1) :
    ceiling m s=Odd60Ramp.ceiling m s := by simp [ceiling,show ¬4*m+1≤s by omega]

theorem after_raise (m s : Nat) (large : 4*m+1≤s) :
    ceiling m s=Odd60Ramp.ceiling m s+bump m := by simp [ceiling,large]

theorem first (m : Nat) : ceiling m (4*m)=4*m*m-2*m+1 := by
  rw [before_raise m _ (by omega),Odd60Ramp.first]

theorem degree_mono (m s : Nat) : Odd60Ramp.minimumDegree m s≤minimumDegree m s :=
  Nat.le_add_right _ _

theorem step (m s : Nat) (base : 4*m≤s) :
    ceiling m (s+1)=ceiling m s+(minimumDegree m (s+1)-1) := by
  have original := Odd60Ramp.step m s base
  by_cases first : s=4*m
  · have originalDegree : Odd60Ramp.minimumDegree m (4*m+1)=(4*m+5)/3 :=
      ite_eq_left (rfl : 4*m+1=4*m+1)
    have raisedDegree : minimumDegree m (4*m+1)=(4*m+5)/3+bump m := by
      unfold minimumDegree
      rw [originalDegree,show (if 4*m+1=4*m+1 then bump m else 0)=bump m from ite_eq_left rfl]
    rw [first] at original
    rw [first,after_raise m _ (by omega),before_raise m _ (by omega),original,originalDegree,raisedDegree]
    omega
  rw [after_raise m _ (by omega),after_raise m _ (by omega),original,minimumDegree,
    ite_eq_right (by omega : ¬s+1=4*m+1),Nat.add_zero]
  omega

theorem terminal60 : ceiling 60 481=37829 := by
  rw [after_raise 60 481 (by decide),Odd60Ramp.terminal60]
  decide

theorem terminal61 : ceiling 61 489=39118 := by
  rw [after_raise 61 489 (by decide),Odd60Ramp.terminal61]
  decide

theorem terminal {m : Nat} (lo : 60≤m) (hi : m≤61) :
    ceiling m (8*m+1)<Odd60Ramp.sourceSecondFloor m := by
  have which : m=60 ∨ m=61 := by omega
  rcases which with rfl|rfl
  · rw [show 8*60+1=481 by decide,terminal60]
    decide
  · rw [show 8*61+1=489 by decide,terminal61]
    decide

/-- The second-colour floor from the previously verified dominant
ceiling `11*m^2+2*m+23`. The dominant bound itself is a separate graph
obligation for the new values of m. -/
def commonSecondFloor (m : Nat) : Nat := (21*m^2+2*m-22)/2

theorem terminal_common {m : Nat} (lo : 60≤m) (hi : m≤61) :
    ceiling m (8*m+1)<commonSecondFloor m := by
  have which : m=60 ∨ m=61 := by omega
  rcases which with rfl|rfl
  · rw [show 8*60+1=481 by decide,terminal60]
    decide
  · rw [show 8*61+1=489 by decide,terminal61]
    decide

structure Core {N : Nat} (m : Nat) (G : Graph N) where
  vertices : List (Fin N)
  distinct : vertices.Nodup
  lower : 4*m≤vertices.length
  upper : vertices.length≤N
  above : ceiling m vertices.length<G.edgeCountIn vertices
  proper : ∀ xs : List (Fin N),xs.Nodup → xs.length<vertices.length →
    G.edgeCountIn xs≤ceiling m xs.length
  minimum : 4*m+1≤vertices.length → ∀ x∈vertices,minimumDegree m vertices.length≤G.degreeIn vertices x

theorem recruit {m : Nat} (lo : 60≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : ceiling m (8*m+1)<(colourGraph colour sym c).edgeCount) :
    Nonempty (Core m (colourGraph colour sym c)) := by
  classical
  let G := colourGraph colour sym c
  let P (s : Nat) := ∃ vertices : List (Fin (8*m+1)), vertices.Nodup ∧
      vertices.length=s ∧ ceiling m s<G.edgeCountIn vertices
  have found : ∃ s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact density
  let s := Nat.find found
  obtain ⟨vertices,distinct,size,above⟩ := Nat.find_spec found
  change vertices.length=s at size
  change ceiling m s<G.edgeCountIn vertices at above
  have proper : ∀ xs : List (Fin (8*m+1)),xs.Nodup → xs.length<s →
      G.edgeCountIn xs≤ceiling m xs.length := by
    intro xs nodup shorter
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min found shorter ⟨xs,nodup,rfl,excess⟩
  have lower : 4*m≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound := AdaptiveCutCaps.actual_small_cap (C:=13) (by omega : 2≤m)
      colour sym c absence vertices distinct (by omega)
    rw [size,←Odd60Ramp.below_first small,←before_raise m s (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have upper : vertices.length≤8*m+1 := by
    have placed := distinct.length_le_of_subset
      (show vertices⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [List.length_finRange] using placed
  have minimum (later : 4*m+1≤s) (x : Fin (8*m+1)) (hx : x∈vertices) :
      minimumDegree m s≤G.degreeIn vertices x := by
    have pred : (vertices.erase x).length+1=s := by
      have nonempty := List.length_pos_of_mem hx
      rw [List.length_erase_of_mem hx,size]
      omega
    have erased := proper (vertices.erase x) (distinct.erase x) (by omega)
    have change' := step m (vertices.erase x).length (by omega)
    rw [pred] at change'
    have deletion := G.edgeCountIn_erase hx
    omega
  exact ⟨⟨vertices,distinct,by simpa only [size] using lower,upper,
    by simpa only [size] using above,by simpa only [size] using proper,
    by simpa only [size] using minimum⟩⟩

theorem first_case {m : Nat} (lo : 60≤m) (hi : m≤61)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (size : K.vertices.length=4*m) :
    ∃ part : {v : Fin (8*m+1) // v∈K.vertices} → Bool,
      ∀ x y : {v : Fin (8*m+1) // v∈K.vertices},colour x.val y.val=c → x≠y → part x≠part y := by
  have dense := K.above
  rw [size,first] at dense
  exact Odd60EvenFirstOrder.first_bipartite lo hi colour sym c absence K.vertices K.distinct
    size (by omega)

#print axioms terminal
#print axioms terminal_common
#print axioms recruit
#print axioms first_case
end Erdos556External.Odd60RaisedRamp
