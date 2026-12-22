module
import all C18ShiftData
import all C18Cycle5
import all C18Cycle5Chord
import all C18Cycle6

namespace Erdos556External.C18FanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

theorem recruit {V : Type u} [Fintype V] {p q δ surplus : Nat}
    (low : 5≤q) (high : q≤6) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 12≤δ) (credit : 17≤δ+surplus) (heavy : 31≤2*δ+surplus)
    (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin (q+1),i.val+1<j.val ∧ (0 < i.val ∨ j.val<q) ∧
      ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i j b c := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin (q+1)) := contacts P (Q.vertex i)
  let v (i : Fin (q+1)) := contacts Q (Q.vertex i)
  let line (i : Fin (q+1)) (z : Z) := G.Adj (Q.vertex i) z.val.val
  let deg (i : Fin (q+1)) := Fintype.card {z : Z // line i z}
  have distant (i j : Fin (q+1)) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
      i.val+1<j.val := by
    by_contra! adjacent
    change i.val < j.val at before
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
        (liftOutside P Q apart) z.val z.property i j (by omega) first.symm second.symm)
  by_contra missing
  have unique (i j : Fin (q+1)) (before : i<j) (eligible : 0 < i.val ∨ j.val<q) (z w : Z)
      (iz : line i z) (jz : line j z) (iw : line i w) (jw : line j w) : z=w := by
    by_contra different
    exact missing ⟨i,j,distant i j before z iz jz,eligible,z,w,different,iz,jz,iw,jw⟩
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have one (i : Fin (q+1)) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have cases : q=5 ∨ q=6 := by omega
  by_cases both : ∃ z : Z,line 0 z ∧ line (Fin.last q) z
  · obtain ⟨z,first,last⟩ := both
    have limited (i j : Fin q) (before : i<j) (x y : Z)
        (ix : line i.castSucc x) (jx : line j.castSucc x)
        (iy : line i.castSucc y) (jy : line j.castSucc y) : x=y :=
      unique i.castSucc j.castSucc before (Or.inr j.isLt) x y ix jx iy jy
    have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin q))) (fun i _=>one i.castSucc)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul] at total
    rcases cases with rfl|rfl
    · have cap := C18Cycle5.cap G roof P Q apart standard z first last
      change (∑ i : Fin 5,u i.castSucc)≤12 at cap
      by_cases chord : G.Adj (Q.vertex 0) (Q.vertex 3)
      · have bill := C18ShiftData.initial5.pay G P Q apart detour limited
        change (∑ i : Fin 5,v i.castSucc)+(∑ i : Fin 5,deg i.castSucc)≤Fintype.card Z+25 at bill
        by_cases short : p≤13
        · have better := C18Cycle5Chord.cap G short P Q apart standard z first last chord
          change (∑ i : Fin 5,u i.castSucc)≤10 at better
          omega
        omega
      have bill := C18ShiftData.initial5.payAbsent G P Q apart detour chord limited
      change (∑ i : Fin 5,v i.castSucc)+(∑ i : Fin 5,deg i.castSucc)≤Fintype.card Z+23 at bill
      omega
    have cap := C18Cycle6.cap G roof P Q apart standard z first last
    change (∑ i : Fin 6,u i.castSucc)≤14 at cap
    have bill := C18ShiftData.initial6.pay G P Q apart detour limited
    change (∑ i : Fin 6,v i.castSucc)+(∑ i : Fin 6,deg i.castSucc)≤Fintype.card Z+36 at bill
    omega
  have allRows (i j : Fin (q+1)) (before : i<j) (x y : Z)
      (ix : line i x) (jx : line j x) (iy : line i y) (jy : line j y) : x=y := by
    by_cases eligible : 0 < i.val ∨ j.val<q
    · exact unique i j before eligible x y ix jx iy jy
    have left : i=0 := Fin.ext (show i.val=0 by omega)
    have right : j=Fin.last q := Fin.ext (show j.val=q by have := j.isLt;omega)
    subst i
    subst j
    exact (both ⟨x,ix,jx⟩).elim
  have onP := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ same=>same)
  change (∑ i : Fin (q+1),u i)+(p+q+1)/(q+2)≤p+q+1 at onP
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (q+1)))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  rcases cases with rfl|rfl
  · have bill := C18ShiftData.all5.pay G P Q apart detour allRows
    change (∑ i : Fin 6,v i)+(∑ i : Fin 6,deg i)≤Fintype.card Z+31 at bill
    change (∑ i : Fin 6,u i)+(p+6)/7≤p+6 at onP
    change 6*δ≤(∑ i : Fin 6,u i)+(∑ i : Fin 6,v i)+(∑ i : Fin 6,deg i) at total
    omega
  have bill := C18ShiftData.all6.pay G P Q apart detour allRows
  change (∑ i : Fin 7,v i)+(∑ i : Fin 7,deg i)≤Fintype.card Z+43 at bill
  change (∑ i : Fin 7,u i)+(p+7)/8≤p+7 at onP
  change 7*δ≤(∑ i : Fin 7,u i)+(∑ i : Fin 7,v i)+(∑ i : Fin 7,deg i) at total
  omega

#print axioms recruit
end Erdos556External.C18FanRecruit
