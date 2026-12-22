module
import all Odd62TwoCuts
import all Odd62FirstBipartiteDeparture
import all Erdos556External.OddFixedRamp188

/-! Recruit an actual least-order induced graph above the exact fixed
62--63 ramp. At the first order the bipartite case is already closed
by the verified cleaned departure. The other cases remain contractual. -/
namespace Erdos556External.Odd62Ramp

open Erdos556 RamseyC9 Odd62TwoCuts
set_option autoImplicit false
set_option maxRecDepth 4096

def surplus (m s : Nat) : Nat :=
  if s=4*m+2 then 22 else
  if s=4*m+3 then 20 else
  if s=4*m+4 then 18 else
  if s=4*m+5 then (if m=62 then 15 else 14) else 8

private def increment (m s : Nat) : Nat := (s+3)/4+surplus m s-1

def ceiling (m s : Nat) : Nat :=
  if s≤4*m then m*s else
  (4*m*m+1)+((List.range (s-(4*m+1))).map fun i=>increment m (4*m+2+i)).sum

theorem first (m : Nat) : ceiling m (4*m+1)=4*m*m+1 := by
  simp [ceiling,show ¬4*m+1≤4*m by omega]

private theorem step (m s : Nat) (base : 4*m+1≤s) :
    ceiling m (s+1)=ceiling m s+increment m (s+1) := by
  have split : s+1-(4*m+1)=s-(4*m+1)+1 := by omega
  have same : 4*m+(2+(s-(4*m+1)))=s+1 := by omega
  simp only [ceiling,show ¬s+1≤4*m by omega,show ¬s≤4*m by omega,ite_false,split,
    List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,Nat.add_zero,Nat.add_assoc,same]

theorem terminal {m : Nat} (lo : 62≤m) (hi : m≤63) :
    ceiling m (8*m+1)<secondFloor m := by
  have cases : m=62 ∨ m=63 := by omega
  rcases cases with rfl|rfl <;> decide

structure Core {N : Nat} (m : Nat) (G : RamseyC9.Graph N) where
  vertices : List (Fin N)
  distinct : vertices.Nodup
  lower : 4*m+1≤vertices.length
  above : ceiling m vertices.length<G.edgeCountIn vertices
  proper : ∀ xs : List (Fin N),xs.Nodup → xs.length<vertices.length →
    G.edgeCountIn xs≤ceiling m xs.length
  minimum : 4*m+2≤vertices.length → ∀ x∈vertices,
    (vertices.length+3)/4 + surplus m vertices.length≤G.degreeIn vertices x

/-- The selected object is induced on its actual vertex list, and every
strictly smaller family lies below the same ramp. -/
theorem recruit {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (density : secondFloor m≤(colourGraph colour sym c).edgeCount) :
    Nonempty (Core m (colourGraph colour sym c)) := by
  classical
  let G := colourGraph colour sym c
  let P (s : Nat) := ∃ vertices : List (Fin (8*m+1)), vertices.Nodup ∧
      vertices.length=s ∧ ceiling m s<G.edgeCountIn vertices
  have found : ∃ s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact (terminal lo hi).trans_le density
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
  have lower : 4*m+1≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound := (fixedSmallCoreFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
      (by omega : 2≤m) colour sym c absence vertices distinct (by omega)
    change G.edgeCountIn vertices≤m*vertices.length at bound
    rw [size] at bound
    have roof : ceiling m s=m*s := by simp [ceiling,show s≤4*m by omega]
    exact (not_lt_of_ge (roof ▸ bound)) above
  have minimum (later : 4*m+2≤s) (x : Fin (8*m+1)) (hx : x∈vertices) :
      (s+3)/4+surplus m s≤G.degreeIn vertices x := by
    have pred : (vertices.erase x).length+1=s := by
      have nonempty := List.length_pos_of_mem hx
      rw [List.length_erase_of_mem hx,size]
      omega
    have erased := proper (vertices.erase x) (distinct.erase x) (by omega)
    have change' := step m (vertices.erase x).length (by omega)
    rw [pred] at change'
    have deletion := G.edgeCountIn_erase hx
    have pos : 1≤surplus m s := by unfold surplus;split_ifs <;> omega
    unfold increment at change'
    omega
  exact ⟨⟨vertices,distinct,by simpa only [size] using lower,
    by simpa only [size] using above,by simpa only [size] using proper,
    by simpa only [size] using minimum⟩⟩

theorem first_case {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (K : Core m (colourGraph colour sym c))
    (size : K.vertices.length=4*m+1)
    (part : {v : Fin (8*m+1) // v∈K.vertices} → Bool)
    (cross : ∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
      colour x.val y.val=c → x≠y → part x≠part y) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c := by
  have enough := K.above
  rw [size,first] at enough
  exact Odd62FirstBipartiteDeparture.from_first_order lo hi colour sym c K.vertices K.distinct
    size (by omega) part cross

/-- Only the non-bipartite exclusion at the first order and the clean
departure at the higher orders remain in the recruited ramp. -/
theorem from_cases {m : Nat} (lo : 62≤m) (hi : m≤63)
    (firstBipartite : ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
      ∀ K : Core m (colourGraph colour sym c), K.vertices.length=4*m+1 →
      ∃ part : {v : Fin (8*m+1) // v∈K.vertices} → Bool,
        ∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
          colour x.val y.val=c → x≠y → part x≠part y)
    (higher : ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
      ∀ K : Core m (colourGraph colour sym c),4*m+2≤K.vertices.length →
        Odd62ActualLayerStop.InitialData (m:=m) colour c) :
    Departure m := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := recruit lo hi colour sym c absence dense
  by_cases first : K.vertices.length=4*m+1
  · obtain ⟨part,cross⟩ := firstBipartite colour sym c absence K first
    exact first_case lo hi colour sym c K first part cross
  have lower := K.lower
  exact higher colour sym c absence K (by omega)

#print axioms terminal
#print axioms recruit
#print axioms from_cases
end Erdos556External.Odd62Ramp
