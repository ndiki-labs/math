module
import all C28LongReorder
import all C24LongFans

namespace Erdos556External.C22LongReorder
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open C28LongChordRoute (Chords Pair)
open C28LongReorder (NearPair Valid position reorder)
set_option autoImplicit false
universe u

theorem neighbors_cap {V : Type u} [Fintype V] {p q δ bits : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (density : Fintype.card V+4≤4*δ ∧ (q=8 → Fintype.card V+5≤4*δ))
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 19≤p) (pHi : p≤19) (qLo : 7≤q) (qHi : q≤9)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (present : Chords q) (correct : ∀ i j,present i j=true → G.Adj (Q.vertex i) (Q.vertex j))
    (legal : Valid bits present)
    (e : Pair q) (i j : Fin (q+1)) (near : NearPair bits e i j)
    (D : Finset (Exterior P Q apart))
    (attach : ∀ z∈D,G.Adj (Q.vertex e.1) z.val.val ∧ G.Adj (Q.vertex e.2) z.val.val) :
    D.card≤3 := by
  classical
  let R := reorder G Q present correct legal
  have apartR (k : Fin (p+1)) (l : Fin (q+1)) : P.vertex k≠R.vertex l := apart k (position q bits l)
  have noR : ¬OutsideExtension P R := by
    rintro ⟨d,lo,hi,W,first,last,free⟩
    apply noDetour
    change W.vertex _=Q.vertex (position q bits 0) at first
    change W.vertex _=Q.vertex (position q bits (Fin.last q)) at last
    exact ⟨d,lo,hi,W,first.trans (congrArg Q.vertex legal.2.1),
      last.trans (congrArg Q.vertex legal.2.2.1),free⟩
  let embed : Exterior P Q apart ↪ Exterior P R apartR :=
    ⟨fun z=>⟨z.val,fun j eq=>z.property (position q bits j) (Subtype.ext (congrArg Subtype.val eq))⟩,
      fun x y same=>Subtype.ext (congrArg (fun z : Exterior P R apartR=>z.val) same)⟩
  have ends (z : Exterior P Q apart) (mem : z∈D) :
      G.Adj (R.vertex i) z.val.val ∧ G.Adj (R.vertex j) z.val.val := by
    change G.Adj (Q.vertex (position q bits i)) z.val.val ∧ G.Adj (Q.vertex (position q bits j)) z.val.val
    rcases near.2.2 with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact attach _ mem
    exact (attach _ mem).symm
  let h := min i.val (q-3)
  have gapLo := near.1
  have gapHi := near.2.1
  have room : h+3≤q := by dsimp [h];omega
  have iBound : h ≤ i.val ∧ i.val ≤ h+3 := by dsimp [h];have bound:=i.isLt;omega
  have jBound : h ≤ j.val ∧ j.val ≤ h+3 := by dsimp [h];have bound:=j.isLt;omega
  let si : Fin 4 := ⟨i.val-h,by omega⟩
  let sj : Fin 4 := ⟨j.val-h,by omega⟩
  have gi : firstRows (liftOutside P R apartR) h room si = (liftOutside P R apartR).vertex i := by
    apply congrArg (liftOutside P R apartR).vertex
    apply Fin.ext
    change h+(i.val-h)=i.val
    omega
  have gj : firstRows (liftOutside P R apartR) h room sj = (liftOutside P R apartR).vertex j := by
    apply congrArg (liftOutside P R apartR).vertex
    apply Fin.ext
    change h+(j.val-h)=j.val
    omega
  by_contra! large
  obtain ⟨fan⟩ := C28LongReroute.fan_of_common G P R apartR h room si sj
    (by change (i.val-h)+1<j.val-h;omega) (D.map embed)
    (a:=4) (by simpa only [Finset.card_map] using (show 4≤D.card by omega)) (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
      rw [gi,gj]
      exact ends w hw)
  apply C24LongFans.exclude G minimum P R apartR (by omega) qLo h room (by decide) (by decide) _
    noStandard noR fan
  have pExact : p=19 := by omega
  rw [pExact]
  change 17+4*((q+2)/2)+Fintype.card V<4*δ+19+q+2+4
  omega

#print axioms neighbors_cap
end Erdos556External.C22LongReorder
