module
import all C32SparseFanScore
import all CroppedUnorderedGapBudget
import all Odd35FourLift

namespace Erdos556External.C32GlobalFanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def Witnesses {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (i j : Fin (q+1)) (b c : Exterior P Q apart) : Prop :=
  b≠c ∧ G.Adj (Q.vertex i) b.val.val ∧ G.Adj (Q.vertex j) b.val.val ∧
    G.Adj (Q.vertex i) c.val.val ∧ G.Adj (Q.vertex j) c.val.val

theorem recruit {V : Type u} [Fintype V] {p q δ surplus : Nat}
    (low : 5≤q) (high : q≤6) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (stock : 25≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin (q+1),i.val+1<j.val ∧ ∃ b c : Exterior P Q apart,Witnesses i j b c := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin (q+1)) := contacts P (Q.vertex i)
  let v (i : Fin (q+1)) := contacts Q (Q.vertex i)
  let line (i : Fin (q+1)) (z : Z) := G.Adj (Q.vertex i) z.val.val
  let deg (i : Fin (q+1)) := Fintype.card {z : Z // line i z}
  let keep (ij : Fin (q+1)×Fin (q+1)) := decide (ij.1.val + 1 < ij.2.val)
  have permitted (i j : Fin (q+1)) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
      keep (i,j)=true := by
    change decide (i.val + 1 < j.val)=true
    apply decide_eq_true
    by_contra! adjacent
    change i.val < j.val at before
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
        (liftOutside P Q apart) z.val z.property i j (by omega) first.symm second.symm)
  by_contra missing
  have noRepeat (i j : Fin (q+1)) (before : i<j) (z w : Z)
      (iz : line i z) (jz : line j z) (iw : line i w) (jw : line j w) : z=w := by
    by_contra different
    exact missing ⟨i,j,of_decide_eq_true (permitted i j before z iz jz),z,w,different,iz,jz,iw,jw⟩
  have outer := C32SparseFanScore.score (by omega : 0<q+1) line keep permitted noRepeat
  change (∑ i,deg i)≤Fintype.card Z+Fintype.card {a : Fin (q+1)×Fin (q+1) // a.1<a.2 ∧ keep a=true} at outer
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have onP := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ same=>same)
  change (∑ i : Fin (q+1),u i)+(p+q+1)/(q+2)≤p+q+1 at onP
  have onQ : (∑ i : Fin (q+1),v i)≤(q+1)*q := by
    have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (q+1)))) (fun i _=>
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i)
    simpa [v] using total
  have one (i : Fin (q+1)) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (q+1)))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have cases : q=5 ∨ q=6 := by omega
  rcases cases with rfl|rfl
  · have cardKeep : Fintype.card {a : Fin 6×Fin 6 // a.1<a.2 ∧ keep a=true}=10 := by decide +kernel
    rw [cardKeep] at outer
    omega
  have cardKeep : Fintype.card {a : Fin 7×Fin 7 // a.1<a.2 ∧ keep a=true}=15 := by decide +kernel
  rw [cardKeep] at outer
  omega

#print axioms recruit
end Erdos556External.C32GlobalFanRecruit
