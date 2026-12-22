module
import all Erdos556External.AdaptiveCutCaps

/-! The shorter odd ramp, with its actual least-order induced core. -/
namespace Erdos556External.Odd31Ramp

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 8192

private def headDegrees : List Nat := [55, 51, 52, 52, 50, 49]

private def extraDegree : Nat → Nat
  | 146 => 1
  | 147 => 1
  | 150 => 1
  | 151 => 1
  | 155 => 1
  | 157 => 1
  | 158 => 1
  | 159 => 2
  | 160 => 1
  | 161 => 1
  | 162 => 1
  | 163 => 2
  | 164 => 1
  | 165 => 1
  | 166 => 1
  | 167 => 2
  | 168 => 1
  | 169 => 1
  | 170 => 1
  | 171 => 2
  | 172 => 1
  | 173 => 1
  | 174 => 1
  | 175 => 1
  | 177 => 1
  | _ => 0

def minimumDegree (m s : Nat) : Nat :=
  if s<4*m+7 then headDegrees[s-(4*m+1)]?.getD 0
  else if s=131 then 44 else if s=132 then 43 else max (m+9) ((s+16)/4)+extraDegree s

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

theorem terminal_value : ceiling 31 249=10115 := by decide +kernel
theorem terminal : ceiling 31 (8*31+1)<10118 := by
  rw [show 8*31+1=249 by decide,terminal_value]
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

theorem recruit {m : Nat} (lo : 31≤m)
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
  let q := (s+16)/4
  let r := (s+16)%4
  2*q*(q-1)+(r+1)*q

private theorem quarter_step (s : Nat) :
    quarterSum (s+1)=quarterSum s+(s+17)/4 := by
  unfold quarterSum
  dsimp only
  have index : s+1+16=s+17 := by omega
  rw [index]
  by_cases wrap : (s+16)%4=3
  · have nextDiv : (s+17)/4=(s+16)/4+1 := by omega
    have nextMod : (s+17)%4=0 := by omega
    rw [nextDiv,nextMod,wrap]
    generalize h : (s+16)/4=q
    cases q <;> (simp <;> ring)
  have sameDiv : (s+17)/4=(s+16)/4 := by omega
  have nextMod : (s+17)%4=(s+16)%4+1 := by omega
  rw [sameDiv,nextMod]
  ring

private def boosts (s : Nat) : Nat :=
  (if 146≤s then 1 else 0)+(if 147≤s then 1 else 0)+(if 150≤s then 1 else 0)+(if 151≤s then 1 else 0)+(if 155≤s then 1 else 0)+(if 157≤s then 1 else 0)+(if 158≤s then 1 else 0)+(if 159≤s then 2 else 0)+(if 160≤s then 1 else 0)+(if 161≤s then 1 else 0)+(if 162≤s then 1 else 0)+(if 163≤s then 2 else 0)+(if 164≤s then 1 else 0)+(if 165≤s then 1 else 0)+(if 166≤s then 1 else 0)+(if 167≤s then 2 else 0)+(if 168≤s then 1 else 0)+(if 169≤s then 1 else 0)+(if 170≤s then 1 else 0)+(if 171≤s then 2 else 0)+(if 172≤s then 1 else 0)+(if 173≤s then 1 else 0)+(if 174≤s then 1 else 0)+(if 175≤s then 1 else 0)+(if 177≤s then 1 else 0)

private theorem extra_after {s : Nat} (large : 177<s) : extraDegree s=0 := by
  unfold extraDegree
  split <;> omega

private theorem boosts_step (s : Nat) : boosts (s+1)=boosts s+extraDegree (s+1) := by
  by_cases after : 177<s+1
  · rw [extra_after after]
    simp [boosts,show 146≤s by omega,show 146≤s+1 by omega,show 147≤s by omega,show 147≤s+1 by omega,show 150≤s by omega,show 150≤s+1 by omega,show 151≤s by omega,show 151≤s+1 by omega,show 155≤s by omega,show 155≤s+1 by omega,show 157≤s by omega,show 157≤s+1 by omega,show 158≤s by omega,show 158≤s+1 by omega,show 159≤s by omega,show 159≤s+1 by omega,show 160≤s by omega,show 160≤s+1 by omega,show 161≤s by omega,show 161≤s+1 by omega,show 162≤s by omega,show 162≤s+1 by omega,show 163≤s by omega,show 163≤s+1 by omega,show 164≤s by omega,show 164≤s+1 by omega,show 165≤s by omega,show 165≤s+1 by omega,show 166≤s by omega,show 166≤s+1 by omega,show 167≤s by omega,show 167≤s+1 by omega,show 168≤s by omega,show 168≤s+1 by omega,show 169≤s by omega,show 169≤s+1 by omega,show 170≤s by omega,show 170≤s+1 by omega,show 171≤s by omega,show 171≤s+1 by omega,show 172≤s by omega,show 172≤s+1 by omega,show 173≤s by omega,show 173≤s+1 by omega,show 174≤s by omega,show 174≤s+1 by omega,show 175≤s by omega,show 175≤s+1 by omega,show 177≤s by omega,show 177≤s+1 by omega]
  have checked : ∀ j : Fin 177,boosts (j.val+1)=boosts j.val+extraDegree (j.val+1) := by
    decide +kernel
  exact checked ⟨s,by omega⟩

private theorem late_degree {s : Nat} (late : 144≤s) :
    minimumDegree 31 s=(s+16)/4+extraDegree s := by
  have noHead : ¬s<4*31+7 := by omega
  have no131 : s≠131 := by omega
  have no132 : s≠132 := by omega
  simp only [minimumDegree,noHead,no131,no132,ite_false]
  have high : 31+9≤(s+16)/4 := by omega
  rw [max_eq_right high]

private theorem compensated (s : Nat) (later : 143≤s) :
    ceiling 31 s+quarterSum 143+(s-143)=4600+quarterSum s+boosts s := by
  induction s with
  | zero => omega
  | succ j ih =>
    by_cases first : j+1=143
    · rw [first]
      decide +kernel
    have old := ih (by omega)
    have bill := step 31 j (by omega)
    have quarter := quarter_step j
    have added := boosts_step j
    rw [late_degree (by omega : 144≤j+1)] at bill
    rw [bill,quarter,added]
    omega

def pairs (s : Nat) : Nat := s*(s-1)/2

theorem pairs_eq (s : Nat) : pairs s=Nat.choose s 2 := by
  have h := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

def fastCap (m s : Nat) : Nat :=
  if s<4*m then
    if s≤2*m then pairs s else pairs (2*m)+pairs (s-2*m+1)
  else if s<144 then ceiling m s else 4600+quarterSum s+boosts s-(quarterSum 143+(s-143))

theorem fastCap_eq {m : Nat} (lo : 31≤m) (hi : m≤31) (s : Nat) :
    fastCap m s=ceiling m s := by
  by_cases small : s<4*m
  · rw [fastCap,ite_eq_left small,below_first small]
    by_cases tiny : s≤2*m
    · rw [ite_eq_left tiny,pairs_eq,AdaptiveCutCaps.cap_small tiny]
    rw [ite_eq_right tiny,pairs_eq,pairs_eq,AdaptiveCutCaps.cap_middle (by omega) (by omega)]
  rw [fastCap,ite_eq_right small]
  by_cases before : s<144
  · exact ite_eq_left before
  have eq : m=31 := by omega
  subst m
  rw [ite_eq_right before,←compensated s (by omega)]
  omega

#print axioms terminal
#print axioms recruit
end Erdos556External.Odd31Ramp
