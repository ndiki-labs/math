module
import all Erdos556External.EvenThreeGroups
import all Erdos556External.EvenTripleCutArithmetic
import all Erdos556External.EvenTriangleRamp116
import all Erdos556External.EvenTailCore1502

/-! Christian Hissibini. The actual edge and order estimates exclude
a partition into three nonempty groups across at most 26 vertices. -/
namespace Erdos556External.EvenTripleCut116

open Erdos556 RamseyC9 EvenRelaxedCore116
open EvenThreeGroups (Groups)
set_option autoImplicit false

private theorem choose_rat {n : Nat} (positive : 1≤n) :
    (Nat.choose n 2 : ℚ)=(n : ℚ)*((n : ℚ)-1)/2 := by
  have two : 2*(Nat.choose n 2 : ℚ)=(n : ℚ)*((n-1 : Nat) : ℚ) := by
    exact_mod_cast (InitialHereditaryCore.choose_twice n)
  rw [Nat.cast_sub positive] at two
  push_cast at two
  linarith

private theorem short_cap {N k : Nat} (large : 116≤k)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x) (blue : Fin 3)
    (absent : ¬ MonochromaticCycle (2*k) colour) (xs : List (Fin N)) (distinct : xs.Nodup)
    (lower : (k : ℚ)≤xs.length) (upper : (xs.length : ℚ)≤3*(k : ℚ)) :
    ((colourGraph colour symmetric blue).edgeCountIn xs : ℚ)≤3*(k : ℚ)*xs.length/2-(k : ℚ)^2 := by
  let G := colourGraph colour symmetric blue
  let n := xs.length
  change (G.edgeCountIn xs : ℚ)≤3*(k : ℚ)*(n : ℚ)/2-(k : ℚ)^2
  have nonneg : 0≤(k : ℚ) := by positivity
  have positive : 1≤n := by
    have lowerN : k≤n := by exact_mod_cast lower
    omega
  by_cases first : n≤2*k
  · have e : (G.edgeCountIn xs : ℚ)≤(Nat.choose n 2 : ℚ) := by
      exact_mod_cast (InitialHereditaryCore.complete_bound G xs)
    rw [choose_rat positive] at e
    have cast : (n : ℚ)≤2*(k : ℚ) := by exact_mod_cast first
    have product := mul_nonneg (sub_nonneg.2 lower) (sub_nonneg.2 cast)
    linarith only [e,product,show 0≤(n : ℚ) by positivity]
  have upperN : n≤3*k := by exact_mod_cast upper
  have e := EvenTailCore1502.refined_list_cap (by omega : 2≤k) xs distinct (by change 2*k≤n;omega)
    (by change n≤4*k;omega) colour symmetric blue absent
  have eQ : (G.edgeCountIn xs : ℚ)≤(Nat.choose (2*k) 2 : ℚ)+(Nat.choose (n-2*k+1) 2 : ℚ) := by
    exact_mod_cast e
  let t := n-2*k
  have nSplit : (n : ℚ)=2*(k : ℚ)+(t : ℚ) := by
    have equality : n=2*k+t := by dsimp only [t];omega
    exact_mod_cast equality
  have tTop : (t : ℚ)+1≤3*(k : ℚ) := by
    have bound : t+1≤3*k := by dsimp only [t];omega
    exact_mod_cast bound
  have product := mul_le_mul_of_nonneg_left tTop (show 0≤(t : ℚ) by positivity)
  change (G.edgeCountIn xs : ℚ)≤(Nat.choose (2*k) 2 : ℚ)+(Nat.choose (t+1) 2 : ℚ) at eQ
  rw [choose_rat (by omega : 1≤2*k),choose_rat (by omega : 1≤t+1)] at eQ
  push_cast at eQ
  rw [nSplit]
  linarith only [eQ,product,nonneg]

private theorem ramp_extra {k s : Nat} (large : 116≤k) (lower : 4*k-2≤s) :
    -3*(k : ℚ)+427/24*((s : ℚ)-4*k)+217/4+((s : ℚ)-4*k)^2/8≤
      (ceiling k s : ℚ)-(k : ℚ)*s := by
  have stock : (4 : ℚ)*(k : ℚ)≤(s : ℚ)+2 := by
    have room : 4*k≤s+2 := by omega
    exact_mod_cast room
  have above : EvenRelaxedCore116.base k≤s := by unfold EvenRelaxedCore116.base;omega
  have lowerCap := EvenTriangleRamp116.below_actual_ceiling large above
  have kValue : 116≤(k : ℚ) := by exact_mod_cast large
  have factor := mul_le_mul_of_nonneg_left
    (show (53/3 : ℚ)≤((k : ℚ)-10)/6 by linarith)
    (show 0≤(s : ℚ)-(4*(k : ℚ)-3) by linarith)
  unfold EvenTriangleRamp116.ramp at lowerCap
  linarith only [lowerCap,factor]

private theorem growth {k x s : Nat} (large : 116≤k) (base : EvenRelaxedCore116.base k≤x) (fits : x≤s) :
    ceiling k x+(k+18)*(s-x)≤ceiling k s := by
  have offsetLower : 19≤offset k := by unfold offset;omega
  have step (t : Nat) (position : x≤t) : ceiling k t+(k+18)≤ceiling k (t+1) := by
    have above : EvenRelaxedCore116.base k≤t := base.trans position
    have round : k-1≤(t+2)/4 := by unfold EvenRelaxedCore116.base at above;omega
    rw [ceiling_step k t (by omega) above]
    omega
  have accrue : ∀ q : Nat, ceiling k x+(k+18)*q≤ceiling k (x+q) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h := step (x+q) (Nat.le_add_right x q)
      rw [Nat.mul_succ]
      change ceiling k x+((k+18)*q+(k+18))≤ceiling k (x+(q+1))
      rw [←Nat.add_assoc x q 1]
      omega
  have ends : x+(s-x)=s := Nat.add_sub_of_le fits
  simpa only [ends] using accrue (s-x)

/-- Exclusion of a true three-group separation once the group sizes are ordered.
The hereditary bound is used only on the actual proper list of the large part. -/
theorem ordered_groups_impossible {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀x y,colour x y=colour y x}
    {blue : Fin 3} (absent : ¬MonochromaticCycle (2*k) colour)
    (H : Core k colour symmetric blue)
    (groups : Groups (colourGraph colour symmetric blue) H.vertices)
    (few : groups.removed.length≤26)
    (sorted : groups.first.length≤groups.middle.length ∧ groups.middle.length≤groups.last.length) :
    False := by
  let G := colourGraph colour symmetric blue
  let A := groups.first++groups.removed
  let B := groups.middle++groups.removed
  let W := groups.removed++groups.last
  let s : ℚ := H.vertices.length
  let j : ℚ := groups.removed.length
  let a : ℚ := A.length
  let b : ℚ := B.length
  let w : ℚ := W.length
  let T : ℚ := ceiling k H.vertices.length
  have allSizes := groups.complete.length_eq
  simp only [List.length_append] at allSizes
  have massN : A.length+B.length+W.length=H.vertices.length+2*groups.removed.length := by
    simp only [A,B,W,List.length_append]
    omega
  have mass : a+b+w=s+2*j := by dsimp only [a,b,w,s,j]; exact_mod_cast massN
  have lower : 4*(k : ℚ)-2≤s := by
    have n : 4*k≤H.vertices.length+2 := by have := H.lower;omega
    have q : 4*(k : ℚ)≤s+2 := by dsimp only [s];exact_mod_cast n
    linarith
  have upper : s≤8*(k : ℚ)-3 := by
    have n : H.vertices.length+3≤8*k := by have := H.upper;omega
    have q : s+3≤8*(k : ℚ) := by dsimp only [s];exact_mod_cast n
    linarith
  have sep : j≤26 := by dsimp only [j];exact_mod_cast few
  have ordered : a≤b ∧ b≤w := by
    have one : A.length≤B.length := by simp only [A,B,List.length_append];omega
    have two : B.length≤W.length := by simp only [B,W,List.length_append];omega
    exact ⟨by dsimp only [a,b];exact_mod_cast one,by dsimp only [b,w];exact_mod_cast two⟩
  let d := (H.vertices.length+1)/4
  have strong : 19≤offset k := by unfold offset;omega
  have floorN : H.vertices.length≤4*d+2 := by dsimp only [d];omega
  have floorQ : s≤4*(d : ℚ)+2 := by dsimp only [s];exact_mod_cast floorN
  have hosts := EvenThreeGroups.side_orders groups (d+(offset k+1)) H.minimum
  have stockA : d+(offset k+1)+1≤A.length := hosts.1
  have stockB : d+(offset k+1)+1≤B.length := hosts.2
  have aStock : d+21≤A.length := by omega
  have bStock : d+21≤B.length := by omega
  have realA : (d : ℚ)+21≤a := by dsimp only [a];exact_mod_cast aStock
  have realB : (d : ℚ)+21≤b := by dsimp only [b];exact_mod_cast bStock
  obtain ⟨distinctA,distinctB,distinctW⟩ := EvenThreeGroups.distinct_lists groups H.distinct
  have linear (ls : List (Fin (8*k-3))) (nd : ls.Nodup) (small : (ls.length : ℚ)<4*(k : ℚ)-3) :
      (G.edgeCountIn ls : ℚ)≤(k : ℚ)*ls.length := by
    have cast : (ls.length : ℚ)≤4*(k : ℚ) := by linarith
    have n : ls.length≤4*k := by exact_mod_cast cast
    exact_mod_cast (EvenTailCore1502.linear_list_cap (by omega : 2≤k) colour symmetric blue absent ls nd n)
  have long (high : 4*(k : ℚ)-3≤w) : (G.edgeCountIn W : ℚ)+(k+18)*(s-w)≤T := by
    have first : 0<groups.first.length := List.length_pos_iff.2 groups.first_nonempty
    have middle : 0<groups.middle.length := List.length_pos_iff.2 groups.middle_nonempty
    have short : W.length<H.vertices.length := by simp only [W,List.length_append];omega
    have cast : 4*(k : ℚ)≤w+3 := by linarith
    have nat : 4*k≤W.length+3 := by
      change 4*(k : ℚ)≤(W.length : ℚ)+3 at cast
      exact_mod_cast cast
    have above : EvenRelaxedCore116.base k≤W.length := by unfold EvenRelaxedCore116.base;omega
    have step := growth large above short.le
    have edges := H.proper W distinctW short
    have count : G.edgeCountIn W+(k+18)*(H.vertices.length-W.length)≤ceiling k H.vertices.length :=
      (Nat.add_le_add_right edges _).trans step
    have exactReal : (G.edgeCountIn W : ℚ)+((k+18 : Nat) : ℚ)*
        ((H.vertices.length-W.length : Nat) : ℚ)≤T := by dsimp only [T];exact_mod_cast count
    rw [Nat.cast_add,Nat.cast_sub short.le] at exactReal
    simpa only [Nat.cast_ofNat,s,w] using exactReal
  have noThree := EvenTripleCutArithmetic.no_three_groups (k : ℚ) s j a b w T
    (G.edgeCountIn A) (G.edgeCountIn B) (G.edgeCountIn W) (by exact_mod_cast large)
    lower upper sep ordered mass (by linarith) (by linarith)
    (ramp_extra large H.lower) (linear A distinctA) (linear B distinctB) (linear W distinctW)
    (short_cap large colour symmetric blue absent A distinctA)
    (short_cap large colour symmetric blue absent B distinctB)
    (short_cap large colour symmetric blue absent W distinctW) long
  have actual : (G.edgeCountIn H.vertices : ℚ)≤(G.edgeCountIn A : ℚ)+
      (G.edgeCountIn B : ℚ)+(G.edgeCountIn W : ℚ) := by
    exact_mod_cast (EvenThreeGroups.edge_budget groups)
  have higher : T<(G.edgeCountIn H.vertices : ℚ) := by dsimp only [T];exact_mod_cast H.above
  linarith only [noThree,actual,higher]

#check ordered_groups_impossible
#print axioms ordered_groups_impossible

end Erdos556External.EvenTripleCut116
