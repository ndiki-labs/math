module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd36SixDetourDense

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem sum_six (f : Fin 6 → Nat) :
    (∑ j : Fin 6,f j)=f 0+f 1+f 2+f 3+f 4+f 5 := by
  have stock : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 6)∉({1,2,3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (1 : Fin 6)∉({2,3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (2 : Fin 6)∉({3,4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (3 : Fin 6)∉({4,5} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (4 : Fin 6)∉({5} : Finset (Fin 6))),Finset.sum_singleton]
  omega

private theorem sum_seven (f : Fin 7 → Nat) :
    (∑ j : Fin 7,f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  have stock : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 7)∉({1,2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (1 : Fin 7)∉({2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7)∉({3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (3 : Fin 7)∉({4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (4 : Fin 7)∉({5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7)∉({6} : Finset (Fin 7))),Finset.sum_singleton]
  omega

theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ) (stock : 11≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P)
    (noShare : ∀ i j : Fin 7, i<j → (i≠0 ∨ j≠6) → ∀ z : Exterior P Q apart,
      ¬(G.Adj (Q.vertex i) z.val.val ∧ G.Adj (Q.vertex j) z.val.val)) : False := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin 7) := contacts P (Q.vertex i)
  let v (i : Fin 7) := contacts Q (Q.vertex i)
  let Row (i : Fin 6) := {z : Z // G.Adj (Q.vertex i.castSucc) z.val.val}
  let project : (Σ i : Fin 6,Row i)→Z := fun p=>p.2.val
  have projectInjective : Function.Injective project := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same : x.val=y.val := eq
    have edgeY : G.Adj (Q.vertex j.castSucc) x.val.val.val := by rw [same];exact y.property
    have bound (k : Fin 6) : k.castSucc≠(6:Fin 7) := by
      intro same
      have val := congrArg Fin.val same
      change k.val=6 at val
      have := k.isLt
      omega
    have ij : i=j := by
      by_contra different
      have notSame : i.castSucc≠j.castSucc := fun hit=>different (Fin.ext (congrArg (fun k : Fin 7=>k.val) hit))
      rcases lt_or_gt_of_ne notSame with lt|gt
      · exact noShare _ _ lt (.inr (bound j)) x.val ⟨x.property,edgeY⟩
      exact noShare _ _ gt (.inr (bound i)) x.val ⟨edgeY,x.property⟩
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext same)
  have external := Fintype.card_le_of_injective project projectInjective
  rw [Fintype.card_sigma] at external
  have order := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at order
  have all := contacts_total G P Q apart standard
  change (∑ i : Fin 7,u i)≤p+7 at all
  rw [sum_seven] at all
  have sixBudget : (∑ i : Fin 6,u i.castSucc)≤p+7 := by
    rw [sum_six]
    change u 0+u 1+u 2+u 3+u 4+u 5≤p+7
    omega
  have localDegree (i : Fin 6) : δ≤u i.castSucc+v i.castSucc+Fintype.card (Row i) := by
    let x : Outside P := ⟨Q.vertex i.castSucc,fun j=>apart j i.castSucc⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have interior (i : Fin 6) : v i.castSucc≤6 :=
    contacts_at_vertex_bound (fun _ h=>G.irrefl h) Q i.castSucc
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6)))
    (fun i _=>localDegree i)
  have cap := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6)))
    (fun i _=>interior i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total cap
  omega

#print axioms impossible
end Erdos556External.Odd36SixDetourDense
