module
import all Erdos556External.ExteriorStrictQuarter
import all Erdos556External.DominantColourDensity
import all Erdos556External.CoreBudgetTail

/-! Private #556, Christian Hissibini. CANDIDATE, not yet compiled.
Selected upstream consumer: r85 IMPAIRS-BLOC1-RAMPE-ET-NOYAUX.md,
"Le graphe minimal de la rampe est 2-connexe", first construction.
Recruit the actual minimum-order induced graph above the ramp, including
its order and actual minimum degree. No hereditary graph is supplied.
Connectivity, bipartiteness and prescribed paths are NOT proved here.
The ceiling below 4m is relaxed to m*s; at 4m and above it is unchanged.
-/
namespace Erdos556External.InitialHereditaryCore
open RamseyC9 Erdos556
set_option autoImplicit false
set_option maxRecDepth 4096

private def quarterSum (s : Nat) : Nat := (s/4+1)*(2*(s/4)+s%4)

/-- The actual ramp, with a harmless upper ceiling below its base. -/
def ceiling (m s : Nat) : Nat :=
  if s<4*m then m*s else quarterSum s+249*s+2*m*(m-499)

private theorem quarter_step (p : Nat) :
    quarterSum (p+1)=quarterSum p+(p+4)/4 := by
  have residue : p%4=0 ∨ p%4=1 ∨ p%4=2 ∨ p%4=3 := by omega
  rcases residue with zero|one|two|three
  all_goals
    have divNext : (p+1)/4=p/4+(if p%4=3 then 1 else 0) := by split_ifs <;> omega
    have remNext : (p+1)%4=if p%4=3 then 0 else p%4+1 := by split_ifs <;> omega
    have divFour : (p+4)/4=p/4+1 := by omega
    simp only [quarterSum,divNext,remNext,divFour]
  · simp only [zero,show (0 : Nat)≠3 by decide,ite_false];ring
  · simp only [one,show (1 : Nat)≠3 by decide,ite_false];ring
  · simp only [two,show (2 : Nat)≠3 by decide,ite_false];ring
  · simp only [three,ite_true];ring

private theorem base_value (m : Nat) (large : 499≤m) :
    ceiling m (4*m)=4*m*m := by
  have div : 4*m/4=m := by omega
  have rem : 4*m%4=0 := by omega
  have reconstruct : m-499+499=m := by omega
  have identity : (m+1)*(2*m)+249*(4*m)+2*m*(m-499)=4*m*m := by
    calc
      _ = 2*m*m+2*m*(m-499+499) := by ring
      _ = _ := by rw [reconstruct];ring
  simpa only [ceiling,Nat.lt_irrefl,ite_false,quarterSum,div,rem,Nat.add_zero] using identity

private theorem ceiling_small (m s : Nat) (large : 499≤m) (small : s≤4*m) :
    ceiling m s=m*s := by
  by_cases strict : s<4*m
  · exact if_pos strict
  · have equal : s=4*m := by omega
    rw [equal,base_value m large]
    ring

private theorem ceiling_step (m p : Nat) (large : 499≤m) (base : 4*m≤p) :
    ceiling m (p+1)=ceiling m p+(p+4)/4+249 := by
  simp only [ceiling,show ¬p+1<4*m by omega,show ¬p<4*m by omega,ite_false,
    quarter_step]
  ring

/-- Used by the actual-cut exclusion, for all orders above the ramp base. -/
theorem ceiling_growth (m b s : Nat) (large : 499≤m) (base : 4*m≤b)
    (ordered : b≤s) : ceiling m b+(m+250)*(s-b)≤ceiling m s := by
  have grow : ∀d:Nat,ceiling m b+(m+250)*d≤ceiling m (b+d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have rate : m+250≤(b+d+4)/4+249 := by omega
      have next : ceiling m (b+(d+1))=ceiling m (b+d)+(b+d+4)/4+249 := by
        simpa only [Nat.add_assoc] using ceiling_step m (b+d) large (by omega)
      have product : (m+250)*(d+1)=(m+250)*d+(m+250) := by ring
      omega
  simpa only [Nat.add_sub_of_le ordered] using grow (s-b)

theorem ceiling_lower (m s : Nat) (large : 499≤m) (base : 4*m≤s) :
    m*s+250*(s-4*m)≤ceiling m s := by
  have lower := ceiling_growth m (4*m) s large (by omega) base
  rw [base_value m large] at lower
  have reconstruct : 4*m+(s-4*m)=s := by omega
  have identity : 4*m*m+(m+250)*(s-4*m)=m*s+250*(s-4*m) := by
    calc
      _ = m*(4*m+(s-4*m))+250*(s-4*m) := by ring
      _ = _ := by rw [reconstruct]
  rw [identity] at lower
  exact lower

private theorem ceiling_short_upper (m d : Nat) (large : 499≤m) (short : d≤40) :
    ceiling m (4*m+d)≤m*(4*m+d)+259*d := by
  induction d with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero,base_value m large]
    exact le_of_eq (by ring)
  | succ d ih =>
    have old := ih (by omega)
    have rate : (4*m+d+4)/4+249≤m+259 := by omega
    have next : ceiling m (4*m+(d+1))=ceiling m (4*m+d)+(4*m+d+4)/4+249 := by
      simpa only [Nat.add_assoc] using ceiling_step m (4*m+d) large (by omega)
    have product : m*(4*m+(d+1))+259*(d+1)=m*(4*m+d)+259*d+(m+259) := by ring
    omega

theorem ceiling_near_base (m s : Nat) (large : 499≤m) (short : s≤4*m+40) :
    ceiling m s≤m*s+10360 := by
  by_cases small : s≤4*m
  · rw [ceiling_small m s large small]
    omega
  · have bound := ceiling_short_upper m (s-4*m) large (by omega)
    rw [Nat.add_sub_of_le (show 4*m≤s by omega)] at bound
    have cap := Nat.mul_le_mul_left 259 (show s-4*m≤40 by omega)
    omega

private theorem global_value (m : Nat) (large : 499≤m) :
    ceiling m (8*m+1)=10*m*m+1000*m+250 := by
  have div : (8*m+1)/4=2*m := by omega
  have rem : (8*m+1)%4=1 := by omega
  have reconstruct : m-499+499=m := by omega
  have identity : (2*m+1)*(2*(2*m)+1)+249*(8*m+1)+2*m*(m-499)=
      10*m*m+1000*m+250 := by
    calc
      _ = 8*m*m+1000*m+250+2*m*(m-499+499) := by ring
      _ = _ := by rw [reconstruct];ring
  simpa only [ceiling,show ¬8*m+1<4*m by omega,ite_false,quarterSum,div,rem] using identity

private theorem global_excess (m : Nat) (tail : 1499≤m) :
    ceiling m (8*m+1)<CoreBudgetTail.dominantFloor m := by
  rw [global_value m (by omega)]
  have product := Nat.mul_le_mul_left (2*m) tail
  have left : (2*m)*1499=2998*m := by ring
  have right : (2*m)*m=2*(m*m) := by ring
  rw [left,right] at product
  have density : 32*m*m+4*m≤3*CoreBudgetTail.dominantFloor m := by
    unfold CoreBudgetTail.dominantFloor
    omega
  have normalise10 : 10*m*m=10*(m*m) := by ring
  have normalise32 : 32*m*m=32*(m*m) := by ring
  rw [normalise10]
  rw [normalise32] at density
  omega

theorem choose_twice (s : Nat) : 2*Nat.choose s 2=s*(s-1) := by
  by_cases zero : s=0
  · simp [zero]
  · have predecessor : s-1+1=s := by omega
    simpa only [Nat.choose_one_right,predecessor,Nat.mul_comm] using
      (Nat.add_one_mul_choose_eq (s-1) 1).symm

theorem complete_bound {N : Nat} (G : Graph N) (xs : List (Fin N)) :
    G.edgeCountIn xs≤Nat.choose xs.length 2 := by
  induction xs with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    have degree : G.degreeIn xs x≤xs.length := List.countP_le_length
    have step : Nat.choose (xs.length+1) 2=xs.length+Nat.choose xs.length 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ xs.length 1
    change G.degreeIn xs x+G.edgeCountIn xs≤Nat.choose (xs.length+1) 2
    rw [step]
    omega

private theorem exterior_numeric (m s : Nat) (lower : 2*m≤s) (upper : s≤4*m) :
    Nat.choose (2*m) 2+Nat.choose (s-2*m+1) 2≤m*s := by
  have first := choose_twice (2*m)
  have second := choose_twice (s-2*m+1)
  have total := Nat.sub_add_cancel lower
  have positive : 1≤s-2*m+1 := by omega
  have product : (s-2*m+1)*(s-2*m)≤2*m*(s-2*m)+2*m := by
    by_cases last : s=4*m
    · subst s
      have rem : 4*m-2*m=2*m := by omega
      rw [rem]
      exact le_of_eq (by ring)
    · have bound : s-2*m+1≤2*m := by omega
      have mult := Nat.mul_le_mul_right (s-2*m) bound
      omega
  have expand : m*s=m*(2*m+(s-2*m)) := by rw [Nat.add_sub_of_le lower]
  have identity : 2*(m*(2*m+(s-2*m)))=2*m*(2*m)+2*m*(s-2*m) := by ring
  have decrement : (2*m)*(2*m-1)+2*m=2*m*(2*m) := by
    by_cases zero : m=0
    · simp [zero]
    · have predecessor : 2*m-1+1=2*m := by omega
      calc
        _ = (2*m)*(2*m-1+1) := by ring
        _ = _ := by rw [predecessor]
  rw [show s-2*m+1-1=s-2*m by omega] at second
  omega

private theorem small_actual_bound {N m : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x)
    (blue : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (xs : List (Fin N)) (distinct : xs.Nodup) (small : xs.length≤4*m) :
    (colourGraph colour symmetric blue).edgeCountIn xs≤m*xs.length := by
  by_cases tiny : xs.length≤2*m
  · have bound := complete_bound (colourGraph colour symmetric blue) xs
    have twice := choose_twice xs.length
    have product := Nat.mul_le_mul_left xs.length (show xs.length-1≤2*m by omega)
    have identity : xs.length*(2*m)=2*(m*xs.length) := by ring
    rw [identity] at product
    omega
  · exact Nat.le_trans (ExteriorStrictQuarter.source_exterior_bound two xs distinct (by omega) small
      colour symmetric blue cycleFree) (exterior_numeric m xs.length (by omega) small)

structure Core {N : Nat} (m : Nat) (colour : Erdos556.EdgeColouring N)
    (symmetric : ∀x y,colour x y=colour y x) (blue : Fin 3) where
  vertices : List (Fin N)
  distinct : vertices.Nodup
  lower : 4*m+1≤vertices.length
  upper : vertices.length≤N
  above : ceiling m vertices.length<(colourGraph colour symmetric blue).edgeCountIn vertices
  proper : ∀xs:List (Fin N),xs.Nodup → xs.length<vertices.length →
    (colourGraph colour symmetric blue).edgeCountIn xs≤ceiling m xs.length
  minimum : ∀x∈vertices,(vertices.length+3)/4+250≤
    (colourGraph colour symmetric blue).degreeIn vertices x

/-- The initial induced graph and its minimum degree are recruited from
every counterexample colouring, with the actual dominant colour retained.
No connectivity, bipartite departure or exact-path premise is discharged. -/
theorem recruit {m : Nat} (tail : 1499≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m≤(colourGraph colour symmetric blue).edgeCount ∧
      Nonempty (Core m colour symmetric blue) := by
  classical
  obtain ⟨blue,density⟩ := DominantColourDensity.recruit_dominant_colour m colour symmetric
  change CoreBudgetTail.dominantFloor m≤(colourGraph colour symmetric blue).edgeCount at density
  let G := colourGraph colour symmetric blue
  let P (s : Nat) := ∃xs:List (Fin (8*m+1)),xs.Nodup ∧ xs.length=s ∧ ceiling m s<G.edgeCountIn xs
  have existsCore : ∃s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact Nat.lt_of_lt_of_le (global_excess m tail) density
  let s := Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩ := Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling m s<G.edgeCountIn vertices at above
  have proper : ∀xs:List (Fin (8*m+1)),xs.Nodup → xs.length<s → G.edgeCountIn xs≤ceiling m xs.length := by
    intro xs nd shorter
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min existsCore shorter ⟨xs,nd,rfl,excess⟩
  have lower : 4*m+1≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound := small_actual_bound (by omega : 2≤m) colour symmetric blue cycleFree vertices distinct (by omega)
    change G.edgeCountIn vertices≤m*vertices.length at bound
    rw [size,← ceiling_small m s (by omega) (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have upper : s≤8*m+1 := by
    have bound := distinct.length_le_of_subset (show vertices⊆List.finRange (8*m+1) from fun _ _ => List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum : ∀x∈vertices,(s+3)/4+250≤G.degreeIn vertices x := by
    intro x hx
    have erased := proper (vertices.erase x) (distinct.erase x)
      (by rw [List.length_erase_of_mem hx,size];omega)
    have lengthStep : (vertices.erase x).length+1=s := by rw [List.length_erase_of_mem hx,size];omega
    have step := ceiling_step m (vertices.erase x).length (by omega) (by omega)
    rw [lengthStep] at step
    have division : ((vertices.erase x).length+4)/4=(s+3)/4 := by omega
    rw [division] at step
    have deletion := G.edgeCountIn_erase hx
    omega
  exact ⟨blue,density,⟨⟨vertices,distinct,by omega,by omega,by simpa only [size] using above,
    by simpa only [size] using proper,by simpa only [size] using minimum⟩⟩⟩

#print axioms Erdos556External.InitialHereditaryCore.recruit
end Erdos556External.InitialHereditaryCore
