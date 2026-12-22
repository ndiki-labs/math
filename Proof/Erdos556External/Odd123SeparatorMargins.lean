module
import all Erdos556External.OddAdaptiveCutLists
import all Erdos556External.Odd123TwoCutCheck

/-! Christian Hissibini, private. Normal two-component margins in
the five short adaptive orders. The exceptional shape is treated
separately on the actual small component. -/
namespace Erdos556External.Odd123SeparatorMargins

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore OddAdaptiveSeparator
open AdaptiveCutCaps Odd123TwoCutCheck OddAdaptiveTwoCutFrontier
set_option autoImplicit false

private theorem high_glued_bounds {m s t offset a z : Nat}
    (large : 123≤m) (offsetLower : 15≤offset) (order : 4*m+1≤s) (few : t≤29)
    (mass : a+z+t=s) (side : degreeAfter s offset t+1≤a)
    (high : degreeAfter s offset t<lowerPath m a) :
    a+t≤m+39 ∧ z+t≤3*m+49 := by
  unfold degreeAfter lowerPath at *
  constructor <;> omega

private theorem extreme_caps {m : Nat} (large : 123≤m) :
    Nat.choose (m+39) 2+Nat.choose (2*m) 2+Nat.choose (m+50) 2<4*m^2 := by
  let M : Int := m
  have pair (n : Nat) (positive : 1≤n) :
      2*(Nat.choose n 2 : Int)=(n : Int)*((n : Int)-1) := by
    have full := InitialHereditaryCore.choose_twice n
    have casted : ((2*Nat.choose n 2 : Nat) : Int)=((n*(n-1) : Nat) : Int) := by
      exact_mod_cast full
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub positive] using casted
  have a := pair (m+39) (by omega)
  have b := pair (2*m) (by omega)
  have c := pair (m+50) (by omega)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at a b c
  have loose := mul_nonneg (show 0≤M-123 by dsimp only [M];omega)
    (show 0≤2*M+72 by dsimp only [M];omega)
  have lifted : (Nat.choose (m+39) 2 : Int)+(Nat.choose (2*m) 2 : Int)+
      (Nat.choose (m+50) 2 : Int)<4*M^2 := by
    change 2*(Nat.choose (m+39) 2 : Int)=(M+39)*(M+39-1) at a
    change 2*(Nat.choose (2*m) 2 : Int)=2*M*(2*M-1) at b
    change 2*(Nat.choose (m+50) 2 : Int)=(M+50)*(M+50-1) at c
    nlinarith only [a,b,c,loose]
  apply Int.ofNat_lt.mp
  push_cast
  exact lifted

theorem margins {m : Nat} (large : 123≤m) (checked : verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬ MonochromaticCycle (2*m+1) colour)
    (K : Core m (max 14 (m/8)-1) colour sym c) (cut : FirstSeparator K)
    (ordinary : ¬exceptional m K.vertices.length cut.removed.ncard (Nat.card cut.A)) :
    let d := degreeAfter K.vertices.length (m/8) cut.removed.ncard
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    (a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2) ∧ lowerPath m a≤d := by
  dsimp only
  classical
  let s := K.vertices.length
  let t := cut.removed.ncard
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let C := max 14 (m/8)-1
  let d := degreeAfter s (m/8) t
  let G := colourGraph colour sym c
  have low : 4*m+1≤s := K.lower
  have high : s≤8*m+1 := K.upper
  have mass : a+z+t=s := cut.mass
  have sorted : a≤z := cut.ordered
  have few : t≤29 := cut.few
  have two : 2≤t := cut.atLeastTwo
  have floor : 15≤m/8 := by omega
  have same : max 14 (m/8)=m/8 := Nat.max_eq_right (by omega)
  have offset : C=m/8-1 := by dsimp only [C];rw [same]
  have room : 2*C+1≤m := by dsimp only [C];omega
  have side : d+1≤a := by
    have raw := cut.aOrder
    change (s+3)/4+(C+1)+1≤a+t at raw
    unfold d degreeAfter
    rw [offset] at raw
    omega
  obtain ⟨P⟩ := OddAdaptiveCutLists.from_cut cut
  let A := P.left++P.removed
  let B := P.removed++P.right
  have sizeA : A.length=a+t := by simp only [A,List.length_append,P.left_size,P.removed_size,a,t]
  have sizeB : B.length=z+t := by
    simp only [B,List.length_append,P.right_size,P.removed_size,z,t,Nat.add_comm]
  have stockA : 0<a := by have := cut.aOrder;omega
  have stockB : 0<z := by omega
  have properA : A.length<s := by omega
  have properB : B.length<s := by omega
  have complete := P.cover.nodup_iff.mpr K.distinct
  have aND : A.Nodup := (List.nodup_append.mp complete).1
  have rearranged : (P.left++(P.removed++P.right)).Nodup := by
    simpa only [List.append_assoc] using complete
  have bND : B.Nodup := (List.nodup_append.mp rearranged).2.1
  have actual := ActualSeparatorBudget.host_edge_budget G K.vertices P.left P.removed P.right P.cover P.noCross
  change G.edgeCountIn K.vertices≤G.edgeCountIn A+G.edgeCountIn B at actual
  have strong := K.above
  change ceiling m C s<G.edgeCountIn K.vertices at strong
  have capSide (W : List (Fin (8*m+1))) (nd : W.Nodup) (proper : W.length<s) :
      G.edgeCountIn W≤cap m C W.length := by
    by_cases small : W.length≤4*m
    · exact actual_small_cap (by omega : 2≤m) colour sym c absence W nd small
    rw [cap_ramp room (by omega : 4*m≤W.length)]
    exact K.proper W nd proper
  have geometry : a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2 := by
    have alternate := checked_sizes large checked low high two few mass sorted side
    rcases alternate with good | special | impossible
    · exact good
    · exact False.elim (ordinary special)
    have ba := capSide A aND properA
    have bb := capSide B bND properB
    rw [sizeA] at ba
    rw [sizeB] at bb
    have capTotal : cap m C (a+t)+cap m C (z+t)≤cap m C s := by
      rw [offset]
      exact impossible
    rw [cap_ramp room (by omega : 4*m≤s)] at capTotal
    omega
  refine ⟨geometry,?_⟩
  by_contra! long
  obtain ⟨sizeSmall,sizeWide⟩ := high_glued_bounds large floor low few mass side long
  have countA := (InitialHereditaryCore.complete_bound G A).trans
    (Nat.choose_le_choose 2 (by omega : A.length≤m+39))
  have countB : G.edgeCountIn B≤Nat.choose (2*m) 2+Nat.choose (m+50) 2 := by
    by_cases small : B.length≤2*m
    · have packed := (InitialHereditaryCore.complete_bound G B).trans (Nat.choose_le_choose 2 small)
      omega
    have ext := ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m)
      B bND (by omega) (by omega) colour sym c absence
    change G.edgeCountIn B≤Nat.choose (2*m) 2+Nat.choose (B.length-2*m+1) 2 at ext
    have identity := Nat.choose_le_choose 2 (show B.length-2*m+1≤m+50 by omega)
    omega
  have strict := extreme_caps large
  have base := base_value m C room
  have growth := VariableSmallCutBudget.ceiling_growth m C (4*m) s (Nat.le_refl _) (by omega)
  simp only [pow_two,Nat.mul_assoc] at *
  omega

#print axioms margins

end Erdos556External.Odd123SeparatorMargins
