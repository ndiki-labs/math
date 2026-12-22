module
import all Erdos556External.InitialHereditaryCore
import all Erdos556External.InitialCutBudget
import all Erdos556External.ActualSeparatorBudget

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
Consumer: r85 IMPAIRS-BLOC1-RAMPE-ET-NOYAUX.md, actual minimal ramp
graph; INITIAL-CORE-CUT80-WORKING-NOTE.md records the selected variant.
Every actual separator of size at most80 is considered. Neither a
connectivity hypothesis nor a cut-edge estimate is supplied to recruit.
The finite-graph connectivity interface and prescribed paths are separate.
-/
namespace Erdos556External.InitialCoreCutExclusion
open RamseyC9 InitialHereditaryCore
set_option autoImplicit false

private theorem choose_int (s : Nat) :
    2*(Nat.choose s 2 : Int)=(s:Int)*((s:Int)-1) := by
  by_cases zero : s=0
  · simp [zero]
  · have lifted := congrArg (fun n:Nat => (n:Int)) (InitialHereditaryCore.choose_twice s)
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤s by omega),Nat.cast_one] using lifted

private theorem small_graph_bound {N m : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) (blue : Fin 3)
    (xs : List (Fin N)) (distinct : xs.Nodup) (short : xs.length≤4*m) :
    2*((colourGraph colour symmetric blue).edgeCountIn xs : Int)≤
      InitialCutBudget.twiceSmall (m:Int) (xs.length:Int) := by
  by_cases tiny : xs.length≤2*m
  · have bound := Int.ofNat_le.mpr (InitialHereditaryCore.complete_bound (colourGraph colour symmetric blue) xs)
    have value := choose_int xs.length
    rw [InitialCutBudget.twiceSmall,if_pos (show (xs.length:Int)≤2*(m:Int) by omega)]
    omega
  · have bound := Int.ofNat_le.mpr (ExteriorStrictQuarter.source_exterior_bound two xs distinct
      (by omega) short colour symmetric blue cycleFree)
    simp only [Nat.cast_add] at bound
    have first := choose_int (2*m)
    have second := choose_int (xs.length-2*m+1)
    have castSecond : ((xs.length-2*m+1 : Nat):Int)=(xs.length:Int)-2*(m:Int)+1 := by
      simp only [Nat.cast_add,Nat.cast_sub (show 2*m≤xs.length by omega),Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_one]
    simp only [Nat.cast_mul,Nat.cast_ofNat] at first
    rw [castSecond] at second
    rw [InitialCutBudget.twiceSmall,if_neg (show ¬(xs.length:Int)≤2*(m:Int) by omega)]
    ring_nf at bound first second ⊢
    omega

private theorem large_gap (m a k : Int) (large : 1499≤m)
    (stock : m+252≤a) (lo : 0≤k) (hi : k≤80) :
    m*a+10360<(m+250)*(a-k) := by
  have product := mul_nonneg (show 0≤m by omega) (show 0≤80-k by omega)
  ring_nf at product ⊢
  omega

private theorem no_ordered_cut {m : Nat} (tail : 1499≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) (blue : Fin 3)
    (H : Core m colour symmetric blue) (A S B : List (Fin (8*m+1)))
    (cover : (A++S++B).Perm H.vertices) (left : A≠[]) (right : B≠[])
    (separator : S.length≤80) (ordered : (A++S).length≤(S++B).length)
    (noCross : ∀x∈A,∀y∈B,¬(colourGraph colour symmetric blue).Adj x y) : False := by
  let G := colourGraph colour symmetric blue
  let s := H.vertices.length
  let a := (A++S).length
  let b := (S++B).length
  let k := S.length
  have aPositive : 0<A.length := List.length_pos_iff.mpr left
  have bPositive : 0<B.length := List.length_pos_iff.mpr right
  have lengthCover := cover.length_eq
  simp only [List.length_append] at lengthCover
  have mass : a+b=s+k := by dsimp [a,b,s,k];simp only [List.length_append];omega
  have ab : a≤b := ordered
  have kCap : k≤80 := separator
  have sLow : 4*m+1≤s := H.lower
  have sHigh : s≤8*m+1 := H.upper
  have aShort : a<s := by dsimp [a,s];simp only [List.length_append];omega
  have bShort : b<s := by dsimp [b,s];simp only [List.length_append];omega
  have totalND : (A++S++B).Nodup := cover.nodup_iff.mpr H.distinct
  have aND : (A++S).Nodup := (List.nodup_append.mp totalND).1
  have bND : (S++B).Nodup := by
    have same : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using totalND
    exact (List.nodup_append.mp same).2.1
  have aBound := H.proper (A++S) aND aShort
  have bBound := H.proper (S++B) bND bShort
  change G.edgeCountIn (A++S)≤ceiling m a at aBound
  change G.edgeCountIn (S++B)≤ceiling m b at bBound
  have budget := ActualSeparatorBudget.host_edge_budget G H.vertices A S B cover noCross
  have above := H.above
  change ceiling m s<G.edgeCountIn H.vertices at above
  have memberExists : ∃x,x∈A := by
    cases A with
    | nil => exact False.elim (left rfl)
    | cons x xs => exact ⟨x,List.mem_cons_self⟩
  obtain ⟨x,hx⟩ := memberExists
  have hostMember : x∈H.vertices := cover.subset (List.mem_append_left B (List.mem_append_left S hx))
  have sideOrder := ActualSeparatorBudget.side_order_of_actual_degree G H.vertices A S B cover noCross
    x hx (H.minimum x hostMember)
  change (s+3)/4+250+1≤A.length+S.length at sideOrder
  have aStock : m+252≤a := by
    dsimp [a]
    rw [List.length_append]
    omega
  by_cases small : b≤4*m
  · let d := s-4*m
    have decomp : (s:Int)=4*(m:Int)+(d:Int) := by dsimp [d];omega
    have gap := InitialCutBudget.small_cut_gap (m:Int) (d:Int) (k:Int) (a:Int) (b:Int)
      (by omega) (by dsimp [d];omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [← decomp] at gap
    have aEdges := small_graph_bound (by omega : 2≤m) colour symmetric cycleFree blue (A++S) aND
      (by change a≤4*m;omega)
    have bEdges := small_graph_bound (by omega : 2≤m) colour symmetric cycleFree blue (S++B) bND small
    change 2*(G.edgeCountIn (A++S):Int)≤InitialCutBudget.twiceSmall (m:Int) (a:Int) at aEdges
    change 2*(G.edgeCountIn (S++B):Int)≤InitialCutBudget.twiceSmall (m:Int) (b:Int) at bEdges
    have ramp := Int.ofNat_le.mpr (ceiling_lower m s (by omega) (by omega))
    change ((m*s+250*d : Nat):Int)≤(ceiling m s:Int) at ramp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ramp
    have total := Int.ofNat_le.mpr budget
    simp only [Nat.cast_add] at total
    have strictlyAbove := Int.ofNat_lt.mpr above
    omega
  · have near := ceiling_near_base m a (by omega) (by omega)
    have growth := ceiling_growth m b s (by omega) (by omega) (by omega)
    have difference : s-b=a-k := by omega
    rw [difference] at growth
    have gapZ := large_gap (m:Int) (a:Int) (k:Int) (by omega) (by omega) (by omega) (by omega)
    have gap : m*a+10360<(m+250)*(a-k) := by
      apply Int.ofNat_lt.mp
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show k≤a by omega)] using gapZ
    omega

/-- Every actual cut is excluded, including both small-side and large-side
orders. The graph and all its degree/edge estimates are constructed upstream. -/
theorem no_bounded_separator {m : Nat} (tail : 1499≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) (blue : Fin 3)
    (H : Core m colour symmetric blue) (A S B : List (Fin (8*m+1)))
    (cover : (A++S++B).Perm H.vertices) (left : A≠[]) (right : B≠[])
    (separator : S.length≤80)
    (noCross : ∀x∈A,∀y∈B,¬(colourGraph colour symmetric blue).Adj x y) : False := by
  by_cases ordered : (A++S).length≤(S++B).length
  · exact no_ordered_cut tail colour symmetric cycleFree blue H A S B cover left right separator ordered noCross
  · have permute : (B++S++A).Perm (A++S++B) := by
      have first : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
      have swap : (B++S).Perm (S++B) := List.perm_append_comm
      simpa only [List.append_assoc] using first.trans (swap.append_left A)
    have reverseOrder : (B++S).length≤(S++A).length := by
      simp only [List.length_append] at ordered ⊢
      omega
    exact no_ordered_cut tail colour symmetric cycleFree blue H B S A (permute.trans cover)
      right left separator reverseOrder (fun x hx y hy edge => noCross y hy x hx ((colourGraph colour symmetric blue).symmetric edge))

def CutFree {m : Nat} (colour : Erdos556.EdgeColouring (8*m+1))
    (symmetric : ∀x y,colour x y=colour y x) (blue : Fin 3) (H : Core m colour symmetric blue) : Prop :=
  ∀A S B:List (Fin (8*m+1)),(A++S++B).Perm H.vertices → A≠[] → B≠[] → S.length≤80 →
    (∀x∈A,∀y∈B,¬(colourGraph colour symmetric blue).Adj x y) → False

/-- Recruit the actual dominant-colour induced core and rule out every
separator of size at most80. No graph, separator bound or connectivity
theorem is supplied as a mathematical hypothesis. -/
theorem recruit {m : Nat} (tail : 1499≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m≤(colourGraph colour symmetric blue).edgeCount ∧
      ∃H:Core m colour symmetric blue,CutFree colour symmetric blue H := by
  obtain ⟨blue,density,⟨H⟩⟩ := InitialHereditaryCore.recruit tail colour symmetric cycleFree
  exact ⟨blue,density,H,no_bounded_separator tail colour symmetric cycleFree blue H⟩

#check Erdos556External.InitialCoreCutExclusion.recruit
#print axioms Erdos556External.InitialCoreCutExclusion.recruit
end Erdos556External.InitialCoreCutExclusion
