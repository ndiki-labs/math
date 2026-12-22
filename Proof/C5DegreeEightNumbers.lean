module
import all C5HighDegreeBudget

/-! Christian Hissibini, private. Exact remaining scalar cases for a
degree-eight vertex after both exterior bounds and the zero-row reserve. -/
namespace Erdos556External.C5DegreeEightNumbers

open C5HighDegreeBudget
set_option autoImplicit false
set_option maxRecDepth 16384

def exteriorCap (z q t : Nat) : Nat :=
  min ((q+t)*z+(8-q-t)*(8-q-t-1)/2)
    ((8-z)*z+(8-z-q-t)+z*(z-1)/2)

def ceiling (z i q t : Nat) : Nat :=
  8+(8-i)+exteriorCap z q t+(8-z-q-t)+2*q+i*t

abbrev Profile (z i q t : Nat) : Prop :=
    (z=0 ∧ (i=8 ∨ i=7 ∨ i=6 ∧ ceiling z i q t≤46))
    ∨ (z=1 ∧ i=5 ∧ 8-z-q-t≤2)
    ∨ (z=4 ∧ i=0 ∧ ceiling z i q t≤46)

private def rowCheck (z i q t : Nat) : Bool :=
  (!decide (fits 8 z i q t)) || decide (4<z) || decide (24<16+i+3*min z 2) ||
    decide (z=0 ∧ 8-z-q-t<3) || decide (ceiling z i q t<46) || decide (Profile z i q t)

private def allRows : Bool :=
  (List.range 9).all (fun z=>(List.range 9).all (fun i=>
    (List.range 9).all (fun q=>(List.range 9).all (fun t=>rowCheck z i q t))))

private theorem checked : allRows=true := by
  set_option maxHeartbeats 0 in
  decide +kernel

theorem classify (z i q t : Nat) (actual : fits 8 z i q t) (zeroCap : z≤4)
    (reserve : 16+i+3*min z 2≤24) (shape : z=0 → 3≤8-z-q-t)
    (dense : 46≤ceiling z i q t) : Profile z i q t := by
  have size := actual.2.1
  have inBound := actual.1
  have zRows := List.all_eq_true.mp checked z (List.mem_range.mpr (by omega))
  have iRows := List.all_eq_true.mp zRows i (List.mem_range.mpr (by omega))
  have qRows := List.all_eq_true.mp iRows q (List.mem_range.mpr (by omega))
  have result := List.all_eq_true.mp qRows t (List.mem_range.mpr (by omega))
  have badShape : ¬(z=0 ∧ 8-z-q-t<3) := fun h=>Nat.not_lt_of_ge (shape h.1) h.2
  simpa [rowCheck,Profile,actual,Nat.not_lt_of_ge zeroCap,Nat.not_lt_of_ge reserve,badShape,
    Nat.not_lt_of_ge dense] using result

#print axioms classify

end Erdos556External.C5DegreeEightNumbers
