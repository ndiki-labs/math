module
import all C24ActualChordBudget
import all C32GlobalFanRecruit
import all C32CompleteFiveRoute

namespace Erdos556External.C22PrefixFanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem one_short {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (i j : Fin (q+1)) (ne : i≠j) (missing : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)+1≤q := by
  classical
  let s := ((Finset.univ : Finset (Fin (q+1))).erase i).erase j
  let map : {a : Fin (q+1) // G.Adj (Q.vertex i) (Q.vertex a)} → {a // a∈s} :=
    fun a=>⟨a.val,Finset.mem_erase.mpr ⟨fun same=>missing (same ▸ a.property),Finset.mem_erase.mpr
      ⟨fun same=>G.irrefl (same ▸ a.property),Finset.mem_univ _⟩⟩⟩
  have bound := Fintype.card_le_of_injective map (fun a b e=>Subtype.ext (congrArg (fun x : {a // a∈s}=>x.val) e))
  change contacts Q (Q.vertex i)≤Fintype.card {a // a∈s} at bound
  rw [Fintype.card_coe] at bound
  have inset : j∈(Finset.univ : Finset (Fin (q+1))).erase i :=
    Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  unfold s at bound
  rw [Finset.card_erase_of_mem inset,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at bound
  have := i.isLt
  have : 0<q := by
    by_contra! small
    have z : q=0 := by omega
    subst q
    exact ne (Fin.ext (by have:=i.isLt;have:=j.isLt;omega))
  omega

theorem recruit {V : Type u} [Fintype V] {p q δ surplus : Nat}
    (low : 5≤q) (high : q≤6) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 20≤δ+surplus) (heavy : 38≤2*δ+surplus) (long : 16≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (prefixCap : q=5 → (∑ i : Fin q,contacts P (Q.vertex i.castSucc))≤p+1)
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
  · have cap : (∑ i : Fin 5,u i)≤p+1 := prefixCap rfl
    have charge := C24ActualChordBudget.five G P Q apart detour noRepeat
    change (∑ i : Fin 5,v i)+(∑ i : Fin 5,deg i)≤Fintype.card Z+25 at charge
    omega
  have charge := C24ActualChordBudget.six G P Q apart detour noRepeat
  change (∑ i : Fin 6,v i)+(∑ i : Fin 6,deg i)≤Fintype.card Z+42 at charge
  omega

#print axioms recruit
end Erdos556External.C22PrefixFanRecruit
