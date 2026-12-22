module
public meta import Lean.PrivateName
import all C24ActualChordBudget
import all C32GlobalFanRecruit
import all C20PrefixPressure
import all C20PrefixData6

namespace Erdos556External.C20PrefixFanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u

private def encode (flags : Fin 6→Bool) : Nat :=
  ∑ i : Fin 6, if flags i then 2^i.val else 0

private theorem encode6 (flags : Fin 6→Bool) : encode flags<64 ∧ ∀ i,(encode flags).testBit i.val=flags i := by
  revert flags
  decide +kernel

macro "c20PrefixKnown%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C24ActualChordBudget `Erdos556External.C24ActualChordBudget.real_edges))

theorem recruit {V : Type u} [Fintype V] {p q δ surplus : Nat}
    (low : 5≤q) (high : q≤6) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 20≤δ+surplus) (heavy : 34≤2*δ+surplus) (long : 14≤p) (roof : p≤17)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin q,i.val+1<j.val ∧
      ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i.castSucc j.castSucc b c := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin q) := contacts P (Q.vertex i.castSucc)
  let v (i : Fin q) := contacts Q (Q.vertex i.castSucc)
  let line (i : Fin q) (z : Z) := G.Adj (Q.vertex i.castSucc) z.val.val
  let deg (i : Fin q) := Fintype.card {z : Z // line i z}
  let keep (ij : Fin q×Fin q) := decide (ij.1.val + 1 < ij.2.val)
  have permitted (i j : Fin q) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
      keep (i,j)=true := by
    change decide (i.val + 1 < j.val)=true
    apply decide_eq_true
    by_contra! adjacent
    change i.val < j.val at before
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
        (liftOutside P Q apart) z.val z.property i.castSucc j.castSucc
        (by change i.val+1=j.val;omega) first.symm second.symm)
  by_contra missing
  have noRepeat (i j : Fin q) (before : i<j) (z w : Z)
      (iz : line i z) (jz : line j z) (iw : line i w) (jw : line j w) : z=w := by
    by_contra different
    exact missing ⟨i,j,of_decide_eq_true (permitted i j before z iz jz),z,w,different,iz,jz,iw,jw⟩
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have onP : (∑ i : Fin q,u i)+(p+q)/(q+1)≤p+q := by
    let T := Q.window (D:=q-1) ⟨0,by omega⟩
    let select (i : Fin q) : Fin (q-1+1) := ⟨i.val,by have := i.isLt;omega⟩
    have once : Function.Injective select := fun i j eq=>Fin.ext (congrArg (fun x : Fin (q-1+1)=>x.val) eq)
    have pay := CroppedUnorderedGapBudget.selected_injective G P T
      (fun a b=>apart a ⟨0+b.val,by have:=b.isLt;omega⟩) standard select once
    have format (i : Fin q) : T.vertex (select i)=Q.vertex i.castSucc := by
      change Q.vertex ⟨0+i.val,_⟩=Q.vertex i.castSucc
      exact congrArg Q.vertex (Fin.ext (by simp))
    simp only [format] at pay
    have same : p+(q-1)+1=p+q := by omega
    simpa only [same] using pay
  have one (i : Fin q) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex i.castSucc,fun j=>apart j i.castSucc⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin q))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have cases : q=5 ∨ q=6 := by omega
  rcases cases with rfl|rfl
  · let flags (i : Fin 6) := decide (G.Adj (Q.vertex (C20PrefixData.chords5.get i).1)
        (Q.vertex (C20PrefixData.chords5.get i).2))
    obtain ⟨guard,knownBits⟩ := encode6 flags
    let mask : Fin 64 := ⟨encode flags,guard⟩
    have charge := C24ActualChordBudget.control G P Q apart (by decide) detour
      C20PrefixData.chords5 C20PrefixData.rules5 knownBits (C20PrefixData.budget5 mask)
      (C20PrefixData.routes5 mask) noRepeat
    change (∑ i : Fin 5,v i)+(∑ i : Fin 5,deg i)≤Fintype.card Z+(if mask.val=63 then 25 else 24) at charge
    by_cases full : mask.val=63
    · simp [full] at charge
      have known : ∀ i j,C24ChordBudgetData.known C20PrefixData.chords5 mask.val i j=true→
          G.Adj (Q.vertex i) (Q.vertex j) :=
        (c20PrefixKnown%) G Q C20PrefixData.chords5 knownBits
      rw [full] at known
      have cap := C20PrefixPressure.cap G roof P Q apart standard known
      change (∑ i : Fin 5,u i)≤15 at cap
      omega
    simp [full] at charge
    omega
  · let flags (i : Fin 6) := decide (G.Adj (Q.vertex (C20PrefixData.chords6.get i).1)
        (Q.vertex (C20PrefixData.chords6.get i).2))
    obtain ⟨guard,knownBits⟩ := encode6 flags
    let mask : Fin 64 := ⟨encode flags,guard⟩
    have charge := C24ActualChordBudget.control G P Q apart (by decide) detour
      C20PrefixData.chords6 C20PrefixData.rules6 knownBits (C20PrefixData.budget6 mask)
      (C20PrefixData.routes6 mask) noRepeat
    change (∑ i : Fin 6,v i)+(∑ i : Fin 6,deg i)≤Fintype.card Z+37 at charge
    omega

#print axioms recruit
end Erdos556External.C20PrefixFanRecruit
