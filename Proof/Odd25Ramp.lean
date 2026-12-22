module
import all Erdos556External.AdaptiveCutCaps

/-! The shorter odd ramp, with its actual least-order induced core. -/
namespace Erdos556External.Odd25Ramp

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 8192

private def degrees : Array Nat := #[50, 48, 47, 37, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 37, 45, 37, 37, 37, 38, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 41, 41, 41, 41, 41, 42, 42, 42, 42, 42, 43, 43, 43, 43, 44, 44, 44, 44, 45, 45, 45, 45, 46, 46, 46, 46, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 52, 52, 52, 52, 53, 53]

def minimumDegree (m s : Nat) : Nat :=
  degrees[s-(4*m+1)]?.getD 0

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

theorem terminal_value : ceiling 25 201=6582 := by decide +kernel
theorem terminal : ceiling 25 (8*25+1)<6584 := by
  rw [show 8*25+1=201 by decide,terminal_value]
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

theorem recruit {m : Nat} (lo : 25≤m)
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


def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

private def capRows : Array Nat := #[2451, 2500, 2547, 2593, 2629, 2661, 2693, 2725, 2757, 2789, 2821, 2853, 2885, 2917, 2949, 2981, 3013, 3045, 3077, 3110, 3143, 3176, 3209, 3243, 3277, 3312, 3347, 3382, 3417, 3453, 3497, 3533, 3569, 3605, 3642, 3679, 3716, 3753, 3790, 3828, 3866, 3904, 3942, 3980, 4018, 4057, 4096, 4135, 4174, 4213, 4253, 4293, 4333, 4373, 4413, 4454, 4495, 4536, 4577, 4618, 4660, 4702, 4744, 4786, 4829, 4872, 4915, 4958, 5002, 5046, 5090, 5134, 5179, 5224, 5269, 5314, 5360, 5406, 5452, 5498, 5545, 5592, 5639, 5686, 5734, 5782, 5830, 5878, 5927, 5976, 6025, 6074, 6124, 6174, 6224, 6274, 6325, 6376, 6427, 6478, 6530, 6582]

def fastCap (m s : Nat) : Nat :=
  if s<4*m then
    if s≤2*m then pairs s else pairs (2*m)+pairs (s-2*m+1)
  else if s≤201 then capRows[s-100]?.getD 0
  else ceiling m s

theorem fastCap_eq {m : Nat} (lo : 25≤m) (hi : m≤25) (s : Nat) :
    fastCap m s=ceiling m s := by
  by_cases small : s<4*m
  · rw [fastCap,ite_eq_left small,below_first small]
    by_cases tiny : s≤2*m
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small tiny]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,AdaptiveCutCaps.cap_middle (by omega) (by omega)]
  rw [fastCap,ite_eq_right small]
  have eq : m=25 := by omega
  subst m
  by_cases before : s≤201
  · rw [ite_eq_left before]
    have checked : ∀ j : Fin 202,100≤j.val → capRows[j.val-100]?.getD 0=ceiling 25 j.val := by
      decide +kernel
    have lowerBound : 100≤s := by omega
    exact checked ⟨s,by omega⟩ lowerBound
  exact ite_eq_right before

#print axioms terminal
#print axioms recruit
end Erdos556External.Odd25Ramp
