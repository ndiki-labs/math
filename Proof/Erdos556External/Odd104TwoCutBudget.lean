module
import all Erdos556External.OddAdaptiveCutLists
import all Erdos556External.Odd104TwoCutCertificate

/-! Christian Hissibini, private. Ordinary margins with the separator
paid once. The certificate covers the geometric failures and the long requested
right lengths, with the separator credit retained. -/
namespace Erdos556External.Odd104TwoCutBudget

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore OddAdaptiveSeparator
open AdaptiveCutCaps Odd104TwoCutCertificate OddAdaptiveTwoCutFrontier
set_option autoImplicit false

theorem margins {m : Nat} (large : 104≤m) (checked : verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬ MonochromaticCycle (2*m+1) colour)
    (K : Core m 12 colour sym c) (cut : FirstSeparator K)
    (ordinary : ¬exceptional m K.vertices.length cut.removed.ncard (Nat.card cut.A)) :
    let d := degreeAfter K.vertices.length 13 cut.removed.ncard
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    (a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2) ∧ lowerPath m a≤d := by
  dsimp only
  classical
  let s := K.vertices.length
  let t := cut.removed.ncard
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let C := 12
  let d := degreeAfter s 13 t
  let G := colourGraph colour sym c
  have low : 4*m+1≤s := K.lower
  have high : s≤8*m+1 := K.upper
  have mass : a+z+t=s := cut.mass
  have sorted : a≤z := cut.ordered
  have few : t≤29 := cut.few
  have two : 2≤t := cut.atLeastTwo
  have room : 2*C+1≤m := by dsimp only [C];omega
  have side : d+1≤a := by
    have raw := cut.aOrder
    change (s+3)/4+(C+1)+1≤a+t at raw
    unfold d degreeAfter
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
  have geometry : a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2 ∧ lowerPath m a≤d := by
    have alternate := checked_sizes large checked low high two few mass sorted side
    rcases alternate with good | special | impossible
    · exact good
    · exact False.elim (ordinary special)
    have ba := capSide A aND properA
    have bb := capSide B bND properB
    have glued := SeparatorCreditActual.glued_two G P.left P.removed P.right P.noCross
    rw [G.edgeCountIn_perm P.cover] at glued
    have counts := SeparatorCreditArithmetic.two glued
      (SeparatorCreditActual.paid_side (m := m) G aND
        (List.sublist_append_right _ _) ba) bb
    have correspond := Odd112CreditFormula.matches (m := m) (C := C)
      (t := P.removed.length) (r := A.length) (by omega)
    change G.edgeCountIn K.vertices+
      SeparatorCreditActual.sizeCredit m A.length P.removed.length (cap m C A.length)≤_ at counts
    rw [correspond,sizeA,sizeB,P.removed_size] at counts
    change G.edgeCountIn K.vertices+Odd112CreditFormula.formula m t (a+t)≤
      cap m C (a+t)+cap m C (z+t) at counts
    change cap m C (a+t)+cap m C (z+t)≤cap m C s+Odd112CreditFormula.formula m t (a+t) at impossible
    rw [cap_ramp room (by omega : 4*m≤s)] at impossible
    omega
  exact ⟨⟨geometry.1,geometry.2.1,geometry.2.2.1⟩,geometry.2.2.2⟩

#print axioms margins

end Erdos556External.Odd104TwoCutBudget
