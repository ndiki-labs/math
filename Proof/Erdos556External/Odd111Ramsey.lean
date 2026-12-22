module
public meta import Lean.PrivateName
import all Erdos556External.LowDeficitFirstColour
import all Erdos556External.Odd112Departure
import all Erdos556External.OddAdaptiveRamsey

/-! Christian Hissibini, private. The stronger first-colour budget
permits a uniform ramp at m=111. In that ramp the corrected numerical
budget excludes every three-component separator. -/
namespace Erdos556External.Odd111Ramsey

open Erdos556 RamseyC9 OddCutBudgetArithmetic188 OddTwoCuts188
open OddFixedActualLayerStop188 ActualBipartiteLayers
open BipartiteLayerTransport OddAdaptiveRamsey
set_option autoImplicit false

macro "odd111Fact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddTwoCuts188 name.getId))

theorem ramsey (twoChecked : Odd112TwoCutCertificate.verify 111=true)
    (threeChecked : Odd112TripleCertificate.verify 111=true) :
    RamseyProperty 223 889 := by
  classical
  let m : Nat := 111
  change RamseyProperty (2*m+1) (8*m+1)
  let floor := LowDeficitFirstColour.secondFloor m
  have departure : Departure m := Odd112Departure.from_core (by decide) (by decide)
    twoChecked threeChecked
  have medium : OddFixedLayerGrowth188.medium m≤floor := by decide
  have gain : VariableHereditaryCore.ceiling m (OddAdaptiveRamp.offset m-1) (8*m+1)<floor := by decide
  have floor_le_dominant : floor≤(total m+2)/3 := by decide
  intro colour sym
  by_contra absence
  obtain ⟨blue,dominant⟩ := DominantColourDensity.recruit_dominant_colour m colour sym
  have density : (total m+2)/3≤edges colour sym blue := by
    simpa only [edges,total,pow_two,Nat.mul_assoc] using dominant
  obtain ⟨S,first,same,extent,side,outer⟩ := recruit_at_density (by decide) departure
    colour sym blue absence medium gain (floor_le_dominant.trans density)
  have firstEdges : edges colour sym blue≤cap m ((exterior S.sides).length-2*m) := by
    rw [←same]
    exact (Nat.le_add_left _ _).trans first.budget
  have better := LowDeficitFirstColour.first_ceiling (by decide : 87≤m) (by decide : m≤111)
    colour sym blue absence S side outer firstEdges
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  have partition := (odd111Fact% Erdos556External.OddTwoCuts188.total_of_palette)
    colour sym blue red green rb.symm gb.symm rg
  have finish (c d : Fin 3) (different : blue≠c)
      (ordered : edges colour sym d≤edges colour sym c)
      (all : edges colour sym blue+edges colour sym c+edges colour sym d=total m) : False := by
    have secondary : floor≤edges colour sym c :=
      LowDeficitFirstColour.from_largest_and_middle all ordered better
    obtain ⟨_,last,_,lastExtent,_,_⟩ := recruit_at_density (by decide) departure
      colour sym c absence medium gain secondary
    refine (odd111Fact% Erdos556External.OddTwoCuts188.contradiction)
      (by decide : 87≤m) different first last (by omega) ?_
    unfold sumFloor
    omega
  by_cases ordered : edges colour sym green≤edges colour sym red
  · exact finish red green rb.symm ordered partition
  exact finish green red gb.symm (by omega) (by omega)

theorem annexA_223 (twoChecked : Odd112TwoCutCertificate.verify 111=true)
    (threeChecked : Odd112TripleCertificate.verify 111=true) :
    AnnexA 223 (4*223-3) :=
  (annexA_iff_ramseyProperty (by decide)).mpr (ramsey twoChecked threeChecked)

#print axioms ramsey
#print axioms annexA_223

end Erdos556External.Odd111Ramsey
