module
import all C36PaidFiveLines
import all Even21StrongFiveLineCharge
import all CroppedUnorderedGapBudget

namespace Erdos556External.C34SixCoreCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
universe u

private def rowsOfOffsets (f : Fin 5→Fin 3) (i : Fin 5) : Fin 7 :=
  ⟨i.val+(f i).val,by have one:=i.isLt; have two:=(f i).isLt;omega⟩

private theorem charged_count (rows : Fin 5→Fin 7) (ordered : StrictMono rows) :
    Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧
      (rows a.1).val+1 < (rows a.2).val ∧ (rows a.2).val ≤ (rows a.1).val+3} ≤ 5 := by
  have rising (i j : Fin 5) (lt : i<j) : (rows i).val < (rows j).val := ordered lt
  have a := rising 0 1 (by decide)
  have b := rising 1 2 (by decide)
  have c := rising 2 3 (by decide)
  have d := rising 3 4 (by decide)
  have roof := (rows 4).isLt
  have interval (i : Fin 5) : i.val ≤ (rows i).val ∧ (rows i).val ≤ i.val+2 := by
    have tags : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases tags with rfl|rfl|rfl|rfl|rfl <;> omega
  let diff (i : Fin 5) : Fin 3 := ⟨(rows i).val-i.val,by have hi:=interval i;omega⟩
  have real : rowsOfOffsets diff=rows := by
    funext i
    apply Fin.ext
    change i.val+((rows i).val-i.val)=(rows i).val
    have lo := (interval i).1
    omega
  have checked : ∀ f : Fin 5→Fin 3,
      (∀ i j, i < j → rowsOfOffsets f i < rowsOfOffsets f j) →
      Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧
        (rowsOfOffsets f a.1).val+1 < (rowsOfOffsets f a.2).val ∧
        (rowsOfOffsets f a.2).val ≤ (rowsOfOffsets f a.1).val+3}≤5 := by
    decide +kernel
  exact real ▸ checked diff (fun i j h=>by rw [real];exact ordered h)

theorem impossible {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (stock : 30≤δ+surplus)
    (long : 14≤p) (P : Path G.Adj (p+1)) (Q : Path G.Adj 7)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (rows : Fin 5→Fin 7) (ordered : StrictMono rows)
    (short : ∀ i j : Fin 5,i<j → ∀ z : Exterior P Q apart,
      G.Adj (Q.vertex (rows i)) z.val.val → G.Adj (Q.vertex (rows j)) z.val.val →
      (rows j).val≤(rows i).val+3)
    (onQ : (∑ i : Fin 5,contacts Q (Q.vertex (rows i)))≤28)
    (noRepeat : ∀ i j : Fin 5,i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex (rows i)) z.val.val → G.Adj (Q.vertex (rows j)) z.val.val →
      G.Adj (Q.vertex (rows i)) w.val.val → G.Adj (Q.vertex (rows j)) w.val.val → z=w) :
    False := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin 7) := contacts P (Q.vertex i)
  let v (i : Fin 7) := contacts Q (Q.vertex i)
  let line (i : Fin 5) (z : Z) := G.Adj (Q.vertex (rows i)) z.val.val
  let deg (i : Fin 5) := Fintype.card {z : Z // line i z}
  have noExtension := ShortWindowDetours.no_lifted_extension P Q apart detour
  have mustPay (i j : Fin 5) (ij : i<j) (z : Z)
      (first : line i z) (last : line j z) :
      (rows i).val+1 < (rows j).val ∧ (rows j).val ≤ (rows i).val+3 := by
    refine ⟨?_,short i j ij z first last⟩
    have sorts : (rows i).val < (rows j).val := ordered ij
    by_contra! close
    have step : (rows i).val+1=(rows j).val := by omega
    apply noExtension
    exact CommonNeighborExtension.consecutive (fun _ _ e=>e.symm)
      (liftOutside P Q apart) z.val z.property (rows i) (rows j) step first.symm last.symm
  have outer := C36PaidFiveLines.score line (fun i j=>(rows i).val+1 < (rows j).val ∧ (rows j).val ≤ (rows i).val+3) mustPay noRepeat
  have cap : Nat.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ (rows a.1).val+1 < (rows a.2).val ∧ (rows a.2).val ≤ (rows a.1).val+3} ≤ 5 := by
    simpa only [Fintype.card_eq_nat_card] using charged_count rows ordered
  have order := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at order
  have onP := CroppedUnorderedGapBudget.selected_injective G P Q apart standard rows ordered.injective
  change (∑ i : Fin 5,u (rows i))+(p+7)/6≤p+7 at onP
  have card := Fintype.card_le_of_injective rows ordered.injective
  simp only [Fintype.card_fin] at card
  have saving : 3≤(p+7)/6 := by omega
  change (∑ i : Fin 5,v (rows i))≤28 at onQ
  have one (i : Fin 5) : δ≤u (rows i)+v (rows i)+deg i := by
    let x : Outside P := ⟨Q.vertex (rows i),fun j=>apart j (rows i)⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have outerBound : (∑ i,deg i)≤Fintype.card Z+
      Nat.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ (rows a.1).val+1 < (rows a.2).val ∧ (rows a.2).val ≤ (rows a.1).val+3} := by
    simpa only [deg,Fintype.card_eq_nat_card] using outer
  omega

#print axioms impossible
end Erdos556External.C34SixCoreCharge
