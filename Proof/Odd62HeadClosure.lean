module
public meta import Lean.PrivateName
import all Odd62HeadCycle
import all Odd62HeadPathCheck
import all Odd64HeadTwoGraph

/-! Close the actual head cut. Three-component exclusion supplies the
large side's robustness, while the small side's edge budget supplies
a spanning path and a spanning path after one additional deletion. -/
namespace Erdos556External.Odd62HeadClosure

open Erdos556 RamseyC9 SimpleGraph Odd62Ramp Odd62HeadGeometry Odd62HeadPathCheck
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false

macro "spanAfterOne%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd64HeadTwoGraph
    `Erdos556External.Odd64HeadTwoGraph.spanning_after_one))

theorem cycle {m : Nat} (lo : 62≤m) (hi : m≤63)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (colourGraph colour sym c)} (later : 4*m+2≤K.vertices.length)
    (top : K.vertices.length≤4*m+5) (cut : FirstSeparator K) (links : TwoShortLinks cut) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let : Fintype cut.A := Fintype.ofFinite cut.A
  let : Fintype cut.B := Fintype.ofFinite cut.B
  let P := cut.A.toSimpleGraph
  let Q := cut.B.toSimpleGraph
  let s := K.vertices.length
  let t := cut.removed.ncard
  let a := Fintype.card cut.A
  let z := Fintype.card cut.B
  let δ := degreeAfter m s t
  let target := 2*m-a-2
  have aSize : a=Nat.card cut.A := (Nat.card_eq_fintype_card (α := cut.A)).symm
  have zSize : z=Nat.card cut.B := (Nat.card_eq_fintype_card (α := cut.B)).symm
  have aOrder : δ+1≤a := by
    rw [aSize]
    have h := cut.aOrder
    have few := cut.few
    dsimp only [δ,degreeAfter,s,t]
    omega
  have sorted : a≤z := by rw [aSize,zSize];exact cut.ordered
  have mass : a+z+t=s := by rw [aSize,zSize];exact cut.mass
  obtain ⟨unpaid,physical⟩ := Odd62HeadCycle.budgets lo absence cut
  rw [←aSize,←zSize] at unpaid physical
  have notPaid : ¬Paid m s t a z := unpaid
  have closure : ClosureFits m s t a z :=
    (covers lo hi later top cut.few aOrder sorted mass).resolve_left notPaid
  obtain ⟨la,lb,dmin,short,stock,degreeBudget,span,deleted⟩ := closure
  have leftBudget : Pᶜ.edgeSet.ncard≤missingCap m s t a z := by
    change Pᶜ.edgeSet.ncard+ceiling m s+1≤Odd62HeadCuts.smallSideBase m t a z at physical
    unfold missingCap
    omega
  have left (v : cut.A) : δ≤TwoPathExtension.degree P.Adj v := by
    have h := cut.aDegree v
    change (K.vertices.length+3)/4+surplus m K.vertices.length≤
      TwoPathExtension.degree P.Adj v+cut.removed.ncard at h
    dsimp only [δ,degreeAfter,s,t]
    omega
  have right (v : cut.B) : δ≤TwoPathExtension.degree Q.Adj v := by
    have h := cut.bDegree v
    change (K.vertices.length+3)/4+surplus m K.vertices.length≤
      TwoPathExtension.degree Q.Adj v+cut.removed.ncard at h
    dsimp only [δ,degreeAfter,s,t]
    omega
  have degreeBudget : Fintype.card cut.B+target+10≤4*δ := degreeBudget
  have stock : target+3≤δ := stock
  have short : 10≤target := short
  obtain ⟨q,under,over,⟨R⟩⟩ := Odd70ClosurePaths.short_window Q right degreeBudget stock short
    cut.bConnected links.b₂ links.b₁ links.bDistinct.symm
  have spanBound : Odd67ClosurePaths.verify a δ Pᶜ.edgeSet.ncard=true :=
    Odd67ClosurePaths.weaken leftBudget span
  have reducedBound : Odd67ClosurePaths.verify (a-1) (δ-1) Pᶜ.edgeSet.ncard=true :=
    Odd67ClosurePaths.weaken leftBudget deleted
  rcases (show q=target ∨ q=target+1 by omega) with rfl|rfl
  · obtain ⟨L⟩ := Odd67ClosurePaths.spanning P (by omega) left spanBound
      links.a₁ links.a₂ links.aDistinct
    exact Odd62HeadCycle.closes_cycle K cut links L R (by dsimp only [a,target];omega)
  obtain ⟨L⟩ := spanAfterOne% P la dmin left reducedBound links.a₁ links.a₂ links.aDistinct
  exact Odd62HeadCycle.closes_cycle K cut links L R (by dsimp only [a,target];omega)

theorem connected {m : Nat} (lo : 62≤m) (hi : m≤63) :
    Odd62FourOrders.HighSurplusConnectivity m := by
  classical
  intro colour sym c absence K later top D few
  by_contra disconnected
  obtain ⟨cut⟩ := minimum_cut lo hi K later top absence ⟨D,few,disconnected⟩
  obtain ⟨links⟩ := two_links lo hi K later top absence cut
  exact absence (cycle lo hi absence later top cut links)

theorem ramsey125 (interpolation : Odd62FirstInterpolation.Interpolation 62) :
    RamseyProperty 125 497 :=
  Odd62FirstInterpolation.ramsey125 interpolation (connected (by decide) (by decide))

theorem ramsey127 (interpolation : Odd62FirstInterpolation.Interpolation 63) :
    RamseyProperty 127 505 :=
  Odd62FirstInterpolation.ramsey127 interpolation (connected (by decide) (by decide))

#print axioms cycle
#print axioms connected
#print axioms ramsey125
#print axioms ramsey127
end Erdos556External.Odd62HeadClosure
