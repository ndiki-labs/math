module
import all Odd60EvenFirstOrder
import all Erdos556External.AdaptiveCutCaps

/-! Exact source ramp for C121 and C123. It starts at 4m, uses the
special degree at 4m+1, and retains the specified surplus-seven
residues for C121. The minimal core is the actual colour family. -/
namespace Erdos556External.Odd60Ramp

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 8192

def seven (m s : Nat) : Prop :=
  m=60 ∧ s%4=1 ∧ ((261≤s ∧ s≤317) ∨ (341≤s ∧ s≤481))

instance (m s : Nat) : Decidable (seven m s) := by unfold seven;infer_instance

def surplus (m s : Nat) : Nat :=
  if s=4*m+2 then 22 else
  if s=4*m+3 then 23 else
  if s=4*m+4 then 20 else
  if s=4*m+5 then (if m=60 then 17 else 15) else
  if s=4*m+6 then 15 else
  if seven m s then 7 else 8

def minimumDegree (m s : Nat) : Nat :=
  if s=4*m+1 then (4*m+5)/3 else (s+3)/4+surplus m s

def ceiling (m s : Nat) : Nat :=
  if s<4*m then AdaptiveCutCaps.cap m 13 s else
  4*m*m-2*m+1+((List.range (s-4*m)).map fun i=>minimumDegree m (4*m+1+i)-1).sum

theorem below_first {m s : Nat} (small : s<4*m) :
    ceiling m s=AdaptiveCutCaps.cap m 13 s := ite_eq_left small

theorem first (m : Nat) : ceiling m (4*m)=4*m*m-2*m+1 := by
  simp [ceiling]

theorem step (m s : Nat) (base : 4*m≤s) :
    ceiling m (s+1)=ceiling m s+(minimumDegree m (s+1)-1) := by
  have split : s+1-4*m=s-4*m+1 := by omega
  have same : 4*m+(1+(s-4*m))=s+1 := by omega
  simp only [ceiling,show ¬s+1<4*m by omega,show ¬s<4*m by omega,ite_false,split,
    List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,Nat.add_zero,Nat.add_assoc,same]

theorem second (m : Nat) :
    ceiling m (4*m+1)=4*m*m-2*m+1+((4*m+5)/3-1) := by
  rw [step m (4*m) (Nat.le_refl _),first,minimumDegree,ite_eq_left rfl]

theorem terminal60 : ceiling 60 481=37827 := by decide +kernel
theorem terminal61 : ceiling 61 489=39117 := by decide +kernel

def sourceSecondFloor (m : Nat) : Nat := if m=60 then 37855 else 39127

theorem terminal {m : Nat} (lo : 60≤m) (hi : m≤61) :
    ceiling m (8*m+1)<sourceSecondFloor m := by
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
  minimum : 4*m+1≤vertices.length → ∀ x∈vertices,
    minimumDegree m vertices.length≤G.degreeIn vertices x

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
    rw [size,←below_first small] at bound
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

#print axioms terminal60
#print axioms terminal61
#print axioms recruit
#print axioms first_case
end Erdos556External.Odd60Ramp
