module
import all Erdos556External.CoupledOddBand798

/-! Private necessary numeric candidate for
ExtendedCoupledOddBand1498.annexA_extension. Christian Hissibini.
The old525-entry root table is deliberately not read outside its domain.
All176 roots below are certified by consecutive-square inequalities,
then identified with Nat.sqrt on this exact domain.
The g,d,f formulas and generic path q are reused at their unchanged types.
These finite numeric contracts alone prove no graph or Ramsey conclusion.
-/
namespace Erdos556External.ExtendedCoupledProfiles1498
open Erdos556 ReserveWindow798 BinomialCertificates
set_option autoImplicit false

private def roots : List Nat := [2494, 2496, 2498, 2500, 2502, 2504, 2505, 2507, 2509, 2511, 2513, 2515, 2517, 2519, 2521, 2522, 2524, 2526, 2528, 2530, 2532, 2534, 2536, 2538, 2539, 2541, 2543, 2545, 2547, 2549, 2551, 2553, 2555, 2556, 2558, 2560, 2562, 2564, 2566, 2568, 2570, 2571, 2573, 2575, 2577, 2579, 2581, 2583, 2585, 2587, 2588, 2590, 2592, 2594, 2596, 2598, 2600, 2602, 2604, 2605, 2607, 2609, 2611, 2613, 2615, 2617, 2619, 2621, 2622, 2624, 2626, 2628, 2630, 2632, 2634, 2636, 2637, 2639, 2641, 2643, 2645, 2647, 2649, 2651, 2653, 2654, 2656, 2658, 2660, 2662, 2664, 2666, 2668, 2670, 2671, 2673, 2675, 2677, 2679, 2681, 2683, 2685, 2687, 2688, 2690, 2692, 2694, 2696, 2698, 2700, 2702, 2703, 2705, 2707, 2709, 2711, 2713, 2715, 2717, 2719, 2720, 2722, 2724, 2726, 2728, 2730, 2732, 2734, 2736, 2737, 2739, 2741, 2743, 2745, 2747, 2749, 2751, 2753, 2754, 2756, 2758, 2760, 2762, 2764, 2766, 2768, 2769, 2771, 2773, 2775, 2777, 2779, 2781, 2783, 2785, 2786, 2788, 2790, 2792, 2794, 2796, 2798, 2800, 2802, 2803, 2805, 2807, 2809, 2811, 2813, 2815, 2817, 2818, 2820, 2822, 2824]
def root (m : Nat) := roots.getD (m-1323) 0
def L (m : Nat) := m+root m-1
def baseline (m : Nat) := L m-134
def reserveSize (m : Nat) := baseline m-freeOrder m

def ReserveValid (m : Nat) : Prop :=
  134≤L m ∧ root m*root m≤32*m*m/9 ∧ 32*m*m/9<(root m+1)*(root m+1) ∧
  reserveSize m≤baseline m ∧ ordinaryMarked m≤baseline m ∧ pivotMarked m≤baseline m ∧
  3≤reserveSize m+1 ∧ 1≤ordinaryMarked m ∧ 2≤pivotMarked m ∧
  baseline m+1≤ordinaryMarked m*(reserveSize m+1) ∧
  2*(baseline m+1)≤pivotMarked m*(reserveSize m+1) ∧
  reserveSize m+freeOrder m=baseline m ∧
  ordinaryEvents m*badFast (baseline m) (reserveSize m) (ordinaryMarked m) 2+
    3*badFast (baseline m) (reserveSize m) (pivotMarked m) 3<
      chooseFast (baseline m) (reserveSize m)
instance (m : Nat) : Decidable (ReserveValid m) := inferInstanceAs (Decidable (_ ∧ _))

def IncidenceValid (m : Nat) : Prop :=
  360060*m<63000*(2*L m) ∧ 2220*m+1830000<1000*(2*L m) ∧
  4220*m+1234000<1000*(2*L m) ∧ 2080*(2*m-witnessOrder m)<512*(2*L m) ∧
  m+SourceParityAttachments798.cliqueCeiling m+2≤L m
instance (m : Nat) : Decidable (IncidenceValid m) := inferInstanceAs (Decidable (_ ∧ _))

def maxMissing (m : Nat) := 2*m+1-SourceParityAttachments798.cliqueCeiling m
def dOrder (m : Nat) := min m (L m-2*m)
def wOrder (m : Nat) := min m (2*witnessOrder m-maxMissing m)
def gapOrder (m : Nat) := 2*m+1-dOrder m-wOrder m

def CliqueValid (m : Nat) : Prop :=
  2≤m ∧ 0<maxMissing m ∧ 0<gapOrder m ∧
  gapOrder m+1≤dOrder m ∧ 2*gapOrder m+1≤wOrder m ∧
  wOrder m≤m ∧ dOrder m≤m ∧ dOrder m+wOrder m+gapOrder m=2*m+1 ∧
  2*m+gapOrder m≤L m ∧ m+1≤dOrder m+wOrder m ∧
  dOrder m+2*m≤L m ∧ wOrder m+maxMissing m≤2*witnessOrder m
instance (m : Nat) : Decidable (CliqueValid m) := inferInstanceAs (Decidable (_ ∧ _))

-- q, firstOrder and b have no root-table dependency.
open CoupledWindowProfiles798 (q firstOrder b CallValid)
def redInput (m previous : Nat) := L m-(witnessOrder m-3-previous)
def greenInput (m previous : Nat) := L m-(witnessOrder m-5-previous)
def redCount (m previous : Nat) := q m (redInput m previous)-(gap m+4)
def greenCount (m previous : Nat) := q m (greenInput m previous)-(gap m+8)
def stage (m : Nat) : Nat → Nat × Nat
  | 0 => let r := redCount m (b m);(r,greenCount m r)
  | i+1 => let r := redCount m (stage m i).2;(r,greenCount m r)
def previous (m i : Nat) := if i=0 then b m else (stage m (i-1)).2
def margin (m : Nat) := min (stage m 2).1 (stage m 2).2
def number (m : Nat) := (margin m-17)/4

def RowValid (m i : Nat) : Prop :=
  CallValid m (redInput m (previous m i)) (gap m+4) ∧
  CallValid m (greenInput m (stage m i).1) (gap m+8) ∧
  witnessOrder m-3≤2*previous m i ∧ witnessOrder m-5≤2*(stage m i).1
instance (m i : Nat) : Decidable (RowValid m i) := inferInstanceAs (Decidable (_ ∧ _))

def WindowValid (m : Nat) : Prop :=
  9≤witnessOrder m ∧ CallValid m (freeOrder m) (gap m) ∧ 4≤b m ∧
  (∀ i : Fin 3,RowValid m i.val) ∧
  witnessOrder m-5≤(stage m 2).1 ∧ witnessOrder m-3≤(stage m 2).2 ∧
  0<number m ∧ 4*number m+17≤margin m ∧ gap m+11≤6*number m ∧
  (gap m+16)/6+1≤witnessOrder m-6 ∧
  max (m+1) (gap m+13)≤2*margin m ∧ gap m+11≤L m-(9*m+4)/5
instance (m : Nat) : Decidable (WindowValid m) := inferInstanceAs (Decidable (_ ∧ _))

def Valid (m : Nat) : Prop := ReserveValid m ∧ IncidenceValid m ∧ CliqueValid m ∧ WindowValid m
instance (m : Nat) : Decidable (Valid m) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem profiles_check : ∀ i : Fin 176,Valid (1323+i.val) := by decide

theorem valid_profile {m : Nat} (lower : 1323≤m) (upper : m≤1498) : Valid m := by
  have actual := profiles_check ⟨m-1323,by omega⟩
  have same : 1323+(m-1323)=m := by omega
  rw [same] at actual
  exact actual

theorem root_correct (m : Nat) (lower : 1323≤m) (upper : m≤1498) :
    root m=Nat.sqrt (32*m*m/9) := by
  have profile := (valid_profile lower upper).1
  have below := profile.2.1
  have above := profile.2.2.1
  have actualBelow := Nat.sqrt_le (32*m*m/9)
  have actualAbove : 32*m*m/9<
      (Nat.sqrt (32*m*m/9)+1)*(Nat.sqrt (32*m*m/9)+1) := Nat.lt_succ_sqrt (32*m*m/9)
  by_cases small : root m<Nat.sqrt (32*m*m/9)
  · have le : root m+1≤Nat.sqrt (32*m*m/9) := by omega
    have bound := (Nat.mul_le_mul le le).trans actualBelow
    omega
  · by_cases large : Nat.sqrt (32*m*m/9)<root m
    · have le : Nat.sqrt (32*m*m/9)+1≤root m := by omega
      have bound := (Nat.mul_le_mul le le).trans below
      omega
    · omega

#check valid_profile
#print axioms valid_profile
#check root_correct
#print axioms root_correct
end Erdos556External.ExtendedCoupledProfiles1498
