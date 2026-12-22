module
public meta import Lean.PrivateName
import all Odd21HeadCycle
import all Odd21HeadNumbers
import all Odd60ShortWindow
import all Erdos556External.PanconnectedByDeletion
import all Odd64HeadTwoGraph

/-! Close the actual head cut. Three-component exclusion supplies the
large side's robustness, while the small side's edge budget supplies
a spanning path and a spanning path after one additional deletion. -/
namespace Erdos556External.Odd21HeadClosure

open Erdos556 RamseyC9 SimpleGraph Odd21Ramp Odd21HeadGeometry Odd21HeadNumbers
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false

macro "spanAfterOne%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd64HeadTwoGraph
    `Erdos556External.Odd64HeadTwoGraph.spanning_after_one))

theorem cycle {m : Nat} (lo : 21≤m) (hi : m≤21)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    {K : Core m (colourGraph colour sym c)} (later : 4*m+1≤K.vertices.length)
    (top : K.vertices.length≤4*m+2) (cut : FirstSeparator K) (links : TwoShortLinks cut) :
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
    have few := cut.few.trans_le (headLimit_le m K.vertices.length)
    have stock := Odd21HeadCuts.degree_floor lo hi later top
    dsimp only [δ,degreeAfter,s,t]
    omega
  have sorted : a≤z := by rw [aSize,zSize];exact cut.ordered
  have mass : a+z+t=s := by rw [aSize,zSize];exact cut.mass
  obtain ⟨unpaid,physical⟩ := Odd21HeadCycle.budgets lo hi cut later top
  rw [←aSize,←zSize] at unpaid physical
  have notPaid : ¬Paid m s t a z := unpaid
  have wide : t<18 := by have h := cut.few; change t<headLimit m s at h; have upper := headLimit_le m s; omega
  have closure : Fits m s t a z :=
    ((covers lo hi later top wide aOrder sorted mass).resolve_left notPaid).2.2 cut.few
  obtain ⟨la,lb,dmin,short,room,route,span,deleted⟩ := closure
  have leftBudget : Pᶜ.edgeSet.ncard≤missingCap m s t a z := by
    have bound : Pᶜ.edgeSet.ncard+(ceiling m s+1)≤ceiling m (z+t)+t*a+Nat.choose a 2 := by
      simpa only [Nat.add_assoc,Odd21HeadCuts.smallSideBase] using physical
    exact Nat.le_sub_of_add_le bound
  have left (v : cut.A) : δ≤TwoPathExtension.degree P.Adj v := by
    have h := cut.aDegree v
    change minimumDegree m K.vertices.length≤
      TwoPathExtension.degree P.Adj v+cut.removed.ncard at h
    dsimp only [δ,degreeAfter,s,t]
    omega
  have right (v : cut.B) : δ≤TwoPathExtension.degree Q.Adj v := by
    have h := cut.bDegree v
    change minimumDegree m K.vertices.length≤
      TwoPathExtension.degree Q.Adj v+cut.removed.ncard at h
    dsimp only [δ,degreeAfter,s,t]
    omega
  have window : ∃ q, target≤q ∧ q≤target+1 ∧
      Nonempty (ComponentPath Q q links.b₂ links.b₁) := by
    rcases route with ⟨short',stock,margin⟩ | dense
    · exact Odd60ShortWindow.short_window Q right margin stock short'
        cut.bConnected links.b₂ links.b₁ links.bDistinct.symm
    have cardEnough : 5≤Fintype.card cut.B := by
      change 5≤z
      omega
    have localDegree (v : cut.B) : Fintype.card cut.B+2≤2*TwoPathExtension.degree Q.Adj v :=
      dense.trans (Nat.mul_le_mul_left _ (right v))
    exact ⟨target,by omega,by omega,PanconnectedByDeletion.prescribed_path Q
      cardEnough localDegree links.bDistinct.symm short room⟩
  obtain ⟨q,under,over,⟨R⟩⟩ := window
  have spanBound : Odd67ClosurePaths.verify a δ Pᶜ.edgeSet.ncard=true :=
    Odd67ClosurePaths.weaken leftBudget span
  have reducedBound : Odd67ClosurePaths.verify (a-1) (δ-1) Pᶜ.edgeSet.ncard=true :=
    Odd67ClosurePaths.weaken leftBudget deleted
  rcases (show q=target ∨ q=target+1 by omega) with rfl|rfl
  · obtain ⟨L⟩ := Odd67ClosurePaths.spanning P (by omega) left spanBound
      links.a₁ links.a₂ links.aDistinct
    exact Odd21HeadCycle.closes_cycle K cut links L R (by dsimp only [a,target];omega)
  obtain ⟨L⟩ := spanAfterOne% P la dmin left reducedBound links.a₁ links.a₂ links.aDistinct
  exact Odd21HeadCycle.closes_cycle K cut links L R (by dsimp only [a,target];omega)

theorem connected {m : Nat} (lo : 21≤m) (hi : m≤21)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (later : 4*m+1≤K.vertices.length)
    (top : K.vertices.length≤4*m+2)
    (D : Set {v : Fin (8*m+1) // v∈K.vertices}) (few : D.ncard<headLimit m K.vertices.length) :
    ((coreGraph K).induce Dᶜ).Connected := by
  classical
  by_contra disconnected
  obtain ⟨cut⟩ := minimum_cut lo hi K later top absence ⟨D,few,disconnected⟩
  obtain ⟨links⟩ := two_links lo hi K later top absence cut
  exact absence (cycle lo hi absence later top cut links)

#print axioms cycle
#print axioms connected
end Erdos556External.Odd21HeadClosure
