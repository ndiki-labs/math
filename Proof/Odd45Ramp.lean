module
import all Erdos556External.AdaptiveCutCaps

/-! The shorter odd ramp, with its actual least-order induced core. -/
namespace Erdos556External.Odd45Ramp

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 8192

private def headDegrees : List Nat := [68,68,69,69,61,61,61,61]

private def reduced (s : Nat) : Prop := 235≤s ∧ (s%4=1 ∨ s%4=2)
private instance (s : Nat) : Decidable (reduced s) := by unfold reduced;infer_instance

def minimumDegree (m s : Nat) : Nat :=
  if s<4*m+9 then headDegrees[s-(4*m+1)]?.getD 0
  else max (m+10) ((s+3)/4+(if reduced s then 5 else 6))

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

theorem terminal {m : Nat} (lower : 45≤m) (upper : m≤45) :
    ceiling m (8*m+1)<(21*m^2+2*m-22)/2 := by
  have same : m=45 := by omega
  subst m
  decide +kernel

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

theorem recruit {m : Nat} (lo : 45≤m)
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


theorem late_degree {m s : Nat} (h : 4*m+9≤s) :
    minimumDegree m s=max (m+10) ((s+3)/4+(if reduced s then 5 else 6)) :=
  ite_eq_right (by omega)

private def count (s : Nat) : Nat := (s+4-237)/4+(s+4-238)/4

private theorem count_step (s : Nat) :
    count (s+1)=count s+(if reduced (s+1) then 1 else 0) := by
  by_cases h : reduced (s+1)
  · rw [ite_eq_left h]
    unfold count
    rcases h with ⟨large,first|second⟩ <;> omega
  rw [ite_eq_right h]
  unfold count reduced at *
  omega

theorem compensated {m : Nat} (lo : 45≤m) (hi : m≤45) (s : Nat) (later : 4*m+12≤s) :
    ceiling m s+count s=VariableHereditaryCore.ceiling m 5 s+13 := by
  have same : m=45 := by omega
  subst m
  induction s with
  | zero => omega
  | succ j ih =>
    by_cases first : j+1=192
    · rw [first]
      decide +kernel
    have old := ih (by omega)
    have actual := step 45 j (by omega)
    have generic := VariableHereditaryCore.ceiling_step 45 5 j (by omega)
    rw [late_degree (by omega : 4*45+9≤j+1)] at actual
    have lower : 45+10≤(j+1+3)/4+(if reduced (j+1) then 5 else 6) := by
      split_ifs with h
      · have large := h.1
        omega
      omega
    rw [max_eq_right lower] at actual
    rw [actual,generic,count_step]
    split_ifs <;> omega

def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

def fastCap (m s : Nat) : Nat :=
  if s<4*m then
    if s≤2*m then pairs s else pairs (2*m)+pairs (s-2*m+1)
  else if s<4*m+12 then ceiling m s else VariableHereditaryCore.ceiling m 5 s+13-count s

theorem fastCap_eq {m : Nat} (lo : 45≤m) (hi : m≤45) (s : Nat) :
    fastCap m s=ceiling m s := by
  by_cases small : s<4*m
  · rw [fastCap,ite_eq_left small,below_first small]
    by_cases tiny : s≤2*m
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small tiny]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,AdaptiveCutCaps.cap_middle (by omega) (by omega)]
  rw [fastCap,ite_eq_right small]
  by_cases before : s<4*m+12
  · exact ite_eq_left before
  rw [ite_eq_right before,←compensated lo hi s (by omega)]
  omega

#print axioms terminal
#print axioms recruit
end Erdos556External.Odd45Ramp
