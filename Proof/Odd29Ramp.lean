module
import all Erdos556External.AdaptiveCutCaps

/-! The shorter odd ramp, with its actual least-order induced core. -/
namespace Erdos556External.Odd29Ramp

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 8192

private def earlyDegrees : Array Nat := #[55, 50, 50, 42, 42, 36, 36, 36, 36, 36, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 41, 42, 42, 42, 46, 47, 43, 43, 44, 47, 44, 44, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 48]

def minimumDegree (m s : Nat) : Nat :=
  if s<177 then earlyDegrees[s-(4*m+1)]?.getD 0 else (s+15)/4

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

theorem terminal_value : ceiling 29 233=8855 := by decide +kernel
theorem terminal : ceiling 29 (8*29+1)<8856 := by
  rw [show 8*29+1=233 by decide,terminal_value]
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

theorem recruit {m : Nat} (lo : 29≤m)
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


private def quarterSum (s : Nat) : Nat :=
  let q := (s+15)/4
  let r := (s+15)%4
  2*q*(q-1)+(r+1)*q

private theorem quarter_step (s : Nat) :
    quarterSum (s+1)=quarterSum s+(s+16)/4 := by
  unfold quarterSum
  dsimp only
  have index : s+1+15=s+16 := by omega
  rw [index]
  by_cases wrap : (s+15)%4=3
  · have nextDiv : (s+16)/4=(s+15)/4+1 := by omega
    have nextMod : (s+16)%4=0 := by omega
    rw [nextDiv,nextMod,wrap]
    generalize h : (s+15)/4=q
    cases q <;> (simp <;> ring)
  have sameDiv : (s+16)/4=(s+15)/4 := by omega
  have nextMod : (s+16)%4=(s+15)%4+1 := by omega
  rw [sameDiv,nextMod]
  ring

private theorem compensated (s : Nat) (later : 176≤s) :
    ceiling 29 s+quarterSum 176+(s-176)=5798+quarterSum s := by
  induction s with
  | zero => omega
  | succ j ih =>
    by_cases first : j+1=176
    · rw [first]
      decide +kernel
    have old := ih (by omega)
    have bill := step 29 j (by omega)
    have quarter := quarter_step j
    rw [minimumDegree,ite_eq_right (by omega : ¬j+1<177)] at bill
    rw [bill,quarter]
    omega

def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

private def headCaps : Array Nat := #[3307, 3361, 3410, 3459, 3500, 3541, 3576, 3611, 3646, 3681, 3716, 3752, 3788, 3824, 3860, 3897, 3934, 3971, 4008, 4046, 4084, 4122, 4160, 4198, 4237, 4276, 4315, 4354, 4394, 4434, 4474, 4514, 4555, 4596, 4637, 4682, 4728, 4770, 4812, 4855, 4901, 4944, 4987, 5031, 5075, 5119, 5163, 5207, 5252, 5297, 5342, 5387, 5432, 5477, 5522, 5567, 5613, 5659, 5705, 5751, 5798]

def fastCap (m s : Nat) : Nat :=
  if s<4*m then
    if s≤2*m then pairs s else pairs (2*m)+pairs (s-2*m+1)
  else if s<177 then headCaps[s-116]?.getD 0
  else 5798+quarterSum s-(quarterSum 176+(s-176))

theorem fastCap_eq {m : Nat} (lo : 29≤m) (hi : m≤29) (s : Nat) :
    fastCap m s=ceiling m s := by
  by_cases small : s<4*m
  · rw [fastCap,ite_eq_left small,below_first small]
    by_cases tiny : s≤2*m
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small tiny]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,AdaptiveCutCaps.cap_middle (by omega) (by omega)]
  rw [fastCap,ite_eq_right small]
  have eq : m=29 := by omega
  subst m
  by_cases before : s<177
  · rw [ite_eq_left before]
    have checked : ∀ j : Fin 177,116≤j.val → headCaps[j.val-116]?.getD 0=ceiling 29 j.val := by
      decide +kernel
    have lowerBound : 116≤s := by omega
    exact checked ⟨s,before⟩ lowerBound
  rw [ite_eq_right before,←compensated s (by omega)]
  omega

#print axioms terminal
#print axioms recruit
end Erdos556External.Odd29Ramp
