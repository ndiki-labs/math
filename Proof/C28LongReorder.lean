module
import all C28LongChordRoute

namespace Erdos556External.C28LongReorder
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open C28LongChordRoute (Chords Pair digit)
set_option autoImplicit false
universe u

def position (q bits : Nat) (i : Fin (q+1)) : Fin (q+1) :=
  ⟨digit bits i.val%(q+1),Nat.mod_lt _ (by omega)⟩

def Valid {q : Nat} (bits : Nat) (present : Chords q) : Prop :=
  Function.Injective (position q bits) ∧ position q bits 0=0 ∧
    position q bits (Fin.last q)=Fin.last q ∧
    ∀ i : Fin q,present (position q bits i.castSucc) (position q bits i.succ)=true

instance {q : Nat} (bits : Nat) (present : Chords q) : Decidable (Valid bits present) := by
  unfold Valid Function.Injective
  infer_instance

def reorder {V : Type u} {q bits : Nat} (G : SimpleGraph V)
    (Q : Path G.Adj (q+1)) (present : Chords q)
    (correct : ∀ i j,present i j=true → G.Adj (Q.vertex i) (Q.vertex j))
    (legal : Valid bits present) : Path G.Adj (q+1) :=
  ⟨Q.vertex ∘ position q bits,Q.injective.comp legal.1,fun i=>correct _ _ (legal.2.2.2 i)⟩

def NearPair {q : Nat} (bits : Nat) (e : Pair q) (i j : Fin (q+1)) : Prop :=
  (i.val + 2 ≤ j.val) ∧ (j.val ≤ i.val + 3) ∧
    ((position q bits i=e.1 ∧ position q bits j=e.2) ∨
      (position q bits i=e.2 ∧ position q bits j=e.1))

instance {q : Nat} (bits : Nat) (e : Pair q) (i j : Fin (q+1)) :
    Decidable (NearPair bits e i j) := by
  unfold NearPair
  infer_instance

theorem neighbors_cap {V : Type u} [Fintype V] {p q δ bits : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (density : Fintype.card V+3≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 23≤p) (pHi : p≤25) (qLo : 7≤q) (qHi : q≤p-16)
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
  exact C28LongFans.exclude_four G minimum density P R apartR pLo pHi qLo qHi h room noStandard noR fan

#print axioms neighbors_cap
end Erdos556External.C28LongReorder
