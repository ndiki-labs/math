module
import all C16Whole
import all C16Inner
import all C16Ring6Data
import all C16FirstSix

namespace Erdos556External.C16FanRecruitSix
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C16Shift C16Ring6Data
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

theorem recruit {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 12≤δ) (credit : 15≤δ+surplus) (heavy : 27≤2*δ+surplus)
    (long : 13≤p) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (noGrowth : ¬ShortExteriorSplice.ExtendsBy P (15-p)) :
    ∃ i j : Fin 7,i.val+1<j.val ∧ (0 < i.val ∨ j.val < 6) ∧
      ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i j b c := by
  classical
  change Target (G:=G) P Q apart
  by_contra missing
  let Z := Exterior P Q apart
  have order := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at order
  have two : ¬ShortExteriorSplice.ExtendsBy P 2 :=
    C16RingPressure.shorter noGrowth (by omega)
  by_cases some : ∃ z : Z,C16Shift.Pure z
  · obtain ⟨z,clean⟩ := some
    have close (a b : Fin 7) (ok : C16Attach.distinguished a b)
        (edge : G.Adj (Q.vertex a) (Q.vertex b)) : False := by
      have bill := C16Inner.total G P Q apart (by decide) (by decide) minimum detour missing
        z clean a b ok edge
      change 6*δ+1≤(∑ i : Fin 6,contacts P (C16Rows.vertex z (C16Rows.middle i)))+Fintype.card Z+32 at bill
      have cap := Outer.cap G roof P Q apart standard two z clean.1 clean.2.1
      omega
    have bill := C16FirstSix.total G P Q apart minimum detour missing z
      (close 1 4 (by decide)) (close 2 4 (by decide)) (close 2 5 (by decide))
    change 6*δ≤(∑ i : Fin 6,contacts P (C16Rows.vertex z (C16Rows.initial i)))+Fintype.card Z+33 at bill
    have cap := First.cap G roof P Q apart standard two z clean.1 clean.2.1
    omega
  by_cases edge : G.Adj (Q.vertex 0) (Q.vertex (Fin.last 6))
  · have bill := C16Whole.total G P Q apart (by decide) (by decide) minimum detour missing
      some true (fun _=>rfl)
    change 7*δ≤(∑ i : Fin 7,contacts P (Q.vertex i))+Fintype.card Z+42 at bill
    have cap := Whole.cap G roof P Q apart standard two edge
    omega
  have bill := C16Whole.total G P Q apart (by decide) (by decide) minimum detour missing
    some false (fun hit=>(edge hit).elim)
  change 7*δ≤(∑ i : Fin 7,contacts P (Q.vertex i))+Fintype.card Z+40 at bill
  have cap := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ same=>same)
  change (∑ i : Fin 7,contacts P (Q.vertex i))+(p+6+1)/8≤p+6+1 at cap
  omega

#print axioms recruit
end Erdos556External.C16FanRecruitSix
