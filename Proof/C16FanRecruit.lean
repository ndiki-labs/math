module
import all C16Whole
import all C16Inner
import all C16Ring5Data

namespace Erdos556External.C16FanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C16Shift C16Ring5Data
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

theorem recruit {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 11≤δ) (credit : 15≤δ+surplus) (heavy : 27≤2*δ+surplus)
    (long : 10≤p) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (noGrowth : ¬ShortExteriorSplice.ExtendsBy P (15-p)) :
    ∃ i j : Fin 6,i.val+1<j.val ∧ (0 < i.val ∨ j.val < 5) ∧
      ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i j b c := by
  classical
  change Target (G:=G) P Q apart
  by_contra missing
  let Z := Exterior P Q apart
  have order := split_order G P Q apart
  change Fintype.card V=p+5+2+Fintype.card Z at order
  have two : ¬ShortExteriorSplice.ExtendsBy P 2 :=
    C16RingPressure.shorter noGrowth (by omega)
  by_cases some : ∃ z : Z,C16Shift.Pure z
  · obtain ⟨z,clean⟩ := some
    have chord : G.Adj (Q.vertex 0) (Q.vertex 1) := C16Rows.forward Q 0 1 rfl
    have bill := C16Inner.total G P Q apart (by decide) (by decide) minimum detour missing
      z clean 0 1 (by decide) chord
    change 5*δ+1≤(∑ i : Fin 5,contacts P (C16Rows.vertex z (C16Rows.middle i)))+Fintype.card Z+22 at bill
    by_cases short : p≤12
    · have three : ¬ShortExteriorSplice.ExtendsBy P 3 := C16RingPressure.shorter noGrowth (by omega)
      have cap := Narrow.cap G roof P Q apart standard three z clean.1 clean.2.1
      omega
    have cap := Outer.cap G roof P Q apart standard two z clean.1 clean.2.1
    omega
  by_cases edge : G.Adj (Q.vertex 0) (Q.vertex (Fin.last 5))
  · have bill := C16Whole.total G P Q apart (by decide) (by decide) minimum detour missing
      some true (fun _=>rfl)
    change 6*δ≤(∑ i : Fin 6,contacts P (Q.vertex i))+Fintype.card Z+30 at bill
    have cap := Whole.cap G roof P Q apart standard two edge
    omega
  have bill := C16Whole.total G P Q apart (by decide) (by decide) minimum detour missing
    some false (fun hit=>(edge hit).elim)
  change 6*δ≤(∑ i : Fin 6,contacts P (Q.vertex i))+Fintype.card Z+28 at bill
  have cap := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ same=>same)
  change (∑ i : Fin 6,contacts P (Q.vertex i))+(p+5+1)/7≤p+5+1 at cap
  omega

#print axioms recruit
end Erdos556External.C16FanRecruit
