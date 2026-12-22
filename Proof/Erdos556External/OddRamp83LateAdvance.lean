module
public meta import Lean.PrivateName
import all Erdos556External.OddRamp83ExteriorRoutes
import all Erdos556External.OddAdaptivePathAdvance

/-! Christian Hissibini, private. The late variable ramps have enough
exterior routes to advance the genuine standard bicycle path. The
finite input checks the two long-detour inequalities at the lower
degree and surplus available after the seed is removed. -/
namespace Erdos556External.OddRamp83LateAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open OddRamp83ExteriorRoutes EvenAdaptiveDetourNumbers
set_option autoImplicit false

def surplus (sectors : Nat) : Nat := if sectors=3 then 41 else if sectors=4 then 29 else 25

def degreeFloor (m sectors : Nat) : Nat := if sectors=5 then m+40 else m+7

private def margin (m sectors p q a : Nat) : Prop :=
  3*(a-1)+3*q+(p+q+1)/((q+1)/4)<surplus sectors+p+2 ∧
  a*((p+5)/2)/2+a*((q+2)/2)<surplus sectors+(a-4)*degreeFloor m sectors+p+q+2

private instance (m sectors p q a : Nat) : Decidable (margin m sectors p q a) := by
  unfold margin
  infer_instance

private def detourOK (m sectors p q : Nat) : Bool :=
  decide (margin m sectors p q 4) ||
    (decide (margin m sectors p q 5) || decide (margin m sectors p q 6))

def verify (m sectors : Nat) : Bool :=
  (List.range (2*m-18)).all fun i =>
    let p := 17+i
    (List.range (width p sectors-8)).all fun j => detourOK m sectors p (7+j)

private theorem margin_of_verified {m sectors p q : Nat} (checked : verify m sectors=true)
    (start : 17≤p) (last : p≤2*m-2) (long : 7≤q) (fits : q+2≤width p sectors) :
    ∃ a,4≤a ∧ a≤6 ∧ margin m sectors p q a := by
  have row := List.all_eq_true.mp checked (p-17) (List.mem_range.mpr (by omega))
  have found := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by
    simpa only [show 17+(p-17)=p by omega] using (show q-7<width p sectors-8 by omega)))
  have okay : detourOK m sectors p q=true := by
    simpa only [show 17+(p-17)=p by omega,show 7+(q-7)=q by omega] using found
  rcases Bool.or_eq_true_iff.mp okay with four | either
  · exact ⟨4,by decide,by decide,of_decide_eq_true four⟩
  rcases Bool.or_eq_true_iff.mp either with five | six
  · exact ⟨5,by decide,by decide,of_decide_eq_true five⟩
  exact ⟨6,by decide,by decide,of_decide_eq_true six⟩

private theorem lift_margin {m sectors p q a n δ : Nat} (lo : 4≤a) (hi : a≤6)
    (stock : degreeFloor m sectors≤δ) (density : n+surplus sectors≤4*δ)
    (numerical : margin m sectors p q a) : LongMargin (n+1) (δ+1) p q a := by
  unfold margin at numerical
  unfold LongMargin
  rw [show n+1-1=n by omega,show δ+1-1=δ by omega]
  have choices : a=4 ∨ a=5 ∨ a=6 := by omega
  rcases choices with rfl | rfl | rfl <;> omega

macro "shortRampFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance name.getId))

theorem «extends» {V : Type} [Fintype V] {m sectors p δ : Nat} (G : SimpleGraph V)
    (range : 83≤m) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5) (last : p≤2*m-2)
    (stock : degreeFloor m sectors≤δ) (density : Fintype.card V+surplus sectors≤4*δ)
    (ambient : 4*m-4≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<8*sectors+1 → (G.induce Dᶜ).Connected)
    (checked : verify m sectors=true)
    (P : Path G.Adj (p+1)) (long : 3≤p) : Extends P := by
  classical
  have minDegree : m+7≤δ := by
    rcases choice with rfl | rfl | rfl
    · exact stock
    · exact stock
    have late : m+40≤δ := stock
    omega
  have available : 25≤surplus sectors := by
    rcases choice with rfl | rfl | rfl <;> decide
  by_cases short : p<17
  · exact (shortRampFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
      G minimum (by omega) (by omega) P long
  by_contra absent
  have estimate : p+6≤4*(δ-(8*sectors+1)) := by
    rcases choice with rfl | rfl | rfl
    · omega
    · omega
    have late : m+40≤δ := stock
    omega
  rcases components_or_route G choice (by omega) minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases (p := p) (δ := δ) G minimum P absent small with all | few <;> omega
  obtain ⟨wide,enough⟩ := enough_departures (p := p) choice (by omega)
  let n := Fintype.card V
  have dSame : δ+1-1=δ := by omega
  have cardinal : n+1-1=n := by omega
  let plan : PathPlan (n+1) (δ+1) (8*sectors+2) p :=
    { threshold := threshold p sectors
      width := width p sectors
      large := by unfold threshold;rcases choice with rfl | rfl | rfl <;> omega
      connected := Nat.min_le_left _ _
      fits := Nat.min_le_right _ _
      wide := wide
      margin := by
        rw [dSame]
        have count : threshold p sectors-1≤8*sectors+1 := by unfold threshold;omega
        exact estimate.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left count _))
      departs := enough
      detours := fun r rLong fit => by
        obtain ⟨a,lo,hi,bound⟩ := margin_of_verified checked (by omega) last rLong fit
        exact ⟨a,lo,hi,lift_margin lo hi stock density bound⟩ }
  apply absent
  exact EvenAdaptiveBicycle.close_detour G (by rwa [dSame]) (by rw [cardinal]) (by rw [dSame];omega)
    plan (by omega) Qlong P Q apart i j far near enter leave

#print axioms «extends»

end Erdos556External.OddRamp83LateAdvance
