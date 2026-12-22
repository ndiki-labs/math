module
import all Even21StrongFiveLineCharge
import all CroppedUnorderedGapBudget

namespace Erdos556External.C38FiveLineCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem impossible {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (stock : 5*q+6<δ+surplus)
    (long : 14≤p) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P)
    (rows : Fin 5→Fin (q+1)) (distinct : Function.Injective rows)
    (noRepeat : ∀ i j : Fin 5,i<j → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex (rows i)) z.val.val → G.Adj (Q.vertex (rows j)) z.val.val →
      G.Adj (Q.vertex (rows i)) w.val.val → G.Adj (Q.vertex (rows j)) w.val.val → z=w) :
    False := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin (q+1)) := contacts P (Q.vertex i)
  let v (i : Fin (q+1)) := contacts Q (Q.vertex i)
  let line (i : Fin 5) (z : Z) := G.Adj (Q.vertex (rows i)) z.val.val
  let deg (i : Fin 5) := Fintype.card {z : Z // line i z}
  have outer := Even21StrongFiveLineCharge.score line noRepeat
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have onP := CroppedUnorderedGapBudget.selected_injective G P Q apart standard rows distinct
  change (∑ i : Fin 5,u (rows i))+(p+q+1)/6≤p+q+1 at onP
  have card := Fintype.card_le_of_injective rows distinct
  simp only [Fintype.card_fin] at card
  have saving : 3≤(p+q+1)/6 := by omega
  have onQ : (∑ i : Fin 5,v (rows i))≤5*q := by
    have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q (rows i))
    simpa using total
  have one (i : Fin 5) : δ≤u (rows i)+v (rows i)+deg i := by
    let x : Outside P := ⟨Q.vertex (rows i),fun j=>apart j (rows i)⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  change (∑ i,deg i)≤Fintype.card Z+10 at outer
  omega

#print axioms impossible
end Erdos556External.C38FiveLineCharge
