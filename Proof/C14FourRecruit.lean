module
import all C14FourCenter
import all C14FourAccount
import all C14FourPlain
import all C14FourInside
import all C14FourRing
import all C14FourLeft
import all C14FourRight
import all C14FourDouble

namespace Erdos556External.C14FourRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open C14FourRates C14FourCover
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u

theorem recruit {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (stock : 12≤δ+surplus)
    (long : 8≤p) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (start finish : Fin (p+1)) (gap : start.val+6=finish.val ∨ (p=11 ∧ start.val+7=finish.val))
    (degreeFloor : 10≤δ)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish))
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (noGrowth : ¬ShortExteriorSplice.ExtendsBy P (13-p)) :
    ∃ i j : Fin 5,i.val+1<j.val ∧ i≠2 ∧ j≠2 ∧
      ∃ b c : Exterior P Q apart,Shared i j b c := by
  classical
  change Target (G:=G) P Q apart
  by_contra missing
  obtain ⟨y,mid⟩ := C14FourCenter.find G minimum degreeFloor roof P Q apart start finish
    gap enter leave standard
  let v := C16Rows.vertex y
  have once := C16Rows.once y
  have out := C16Rows.outside y
  let U := ∑ i : Fin 5,contacts P (v (rows i))
  let c := decide (G.Adj (Q.vertex 0) (Q.vertex 4))
  let d := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
  let g := decide (G.Adj (Q.vertex 0) y.val.val)
  let h := decide (G.Adj (Q.vertex 4) y.val.val)
  have pay := C14FourAccount.total G minimum P Q apart detour y mid missing
  change 5*δ≤U+Fintype.card (Exterior P Q apart)+room c d g h at pay
  have order := split_order G P Q apart
  change Fintype.card V=p+4+2+Fintype.card (Exterior P Q apart) at order
  have bound : p+18≤U+room c d g h := by omega
  by_cases pair : (g && h)=true
  · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pair
    have cap : U+1≤p := C14FourDouble.bound G P standard noGrowth v once out
      start finish long roof gap enter leave (Q.step 0) (of_decide_eq_true left)
      (Q.step 1) (Q.step 2) mid (Q.step 3) (of_decide_eq_true right)
    rw [room,ite_eq_left pair] at bound
    omega
  rw [room,ite_eq_right pair] at bound
  by_cases ring : c=true
  · have cap : U≤p := C14FourRing.bound G P standard noGrowth v once out
      start finish long roof gap enter leave (Q.step 0) (of_decide_eq_true ring)
      (Q.step 1) (Q.step 2) mid (Q.step 3)
    rw [ite_eq_left ring] at bound
    omega
  rw [ite_eq_right ring] at bound
  by_cases inner : (d || g || h)=true
  · have cap : U≤p+2 := by
      rcases Bool.or_eq_true_iff.mp inner with either|right
      · rcases Bool.or_eq_true_iff.mp either with inside|left
        · exact C14FourInside.bound G P standard noGrowth v once out start finish long roof
            gap enter leave (Q.step 0) (Q.step 1) (of_decide_eq_true inside) (Q.step 2) mid (Q.step 3)
        exact C14FourLeft.bound G P standard noGrowth v once out start finish long roof
          gap enter leave (Q.step 0) (of_decide_eq_true left) (Q.step 1) (Q.step 2) mid (Q.step 3)
      exact C14FourRight.bound G P standard noGrowth v once out start finish long roof
        gap enter leave (Q.step 0) (Q.step 1) (Q.step 2) mid (Q.step 3) (of_decide_eq_true right)
    rw [ite_eq_left inner] at bound
    omega
  have cap : U≤p+4 := C14FourPlain.bound G P standard noGrowth v once out
    start finish long roof gap enter leave (Q.step 0) (Q.step 1) (Q.step 2) mid (Q.step 3)
  rw [ite_eq_right inner] at bound
  omega

#print axioms recruit
end Erdos556External.C14FourRecruit
