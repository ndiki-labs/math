module
import all Erdos556External.Even47DetourIncidence

/-! Four selected vertices of the detour can charge each exterior vertex
at most once when shared neighbours are ruled out. Overlapping such
quadruples forces too many contacts with the main path. -/
namespace Erdos556External.Odd39SixDetourDense

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem sum_four (f : Fin 4 → Nat) :
    (∑ i : Fin 4,f i)=fourSum f := by
  have univ_four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
  rw [univ_four,Finset.sum_insert (by decide : (0:Fin 4)∉({1,2,3}:Finset (Fin 4))),
    Finset.sum_insert (by decide : (1:Fin 4)∉({2,3}:Finset (Fin 4))),
    Finset.sum_insert (by decide : (2:Fin 4)∉({3}:Finset (Fin 4))),Finset.sum_singleton]
  unfold fourSum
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

private def quad (a b c d : Fin 7) (i : Fin 4) : Fin 7 :=
  if i=0 then a else if i=1 then b else if i=2 then c else d

set_option maxHeartbeats 2500000 in
theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ) (long : 13≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P)
    (noShare : ∀ i j : Fin 7, i<j → (i≠0 ∨ j≠6) → ∀ z : Exterior P Q apart,
      ¬(G.Adj (Q.vertex i) z.val.val ∧ G.Adj (Q.vertex j) z.val.val)) : False := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin 7) := contacts P (Q.vertex i)
  let v (i : Fin 7) := contacts Q (Q.vertex i)
  have order := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at order
  have cap (i : Fin 7) : v i≤6 := contacts_at_vertex_bound (fun _ h=>G.irrefl h) Q i
  have selected (q : Fin 4 → Fin 7) (injective : Function.Injective q)
      (opposite : ∀ i j : Fin 4,q i≠0 ∨ q j≠6) :
      p≤fourSum (fun i=>u (q i)) := by
    let W (i : Fin 4) : Outside P := ⟨Q.vertex (q i),fun j=>apart j (q i)⟩
    let Row (i : Fin 4) := {z : Z // G.Adj (Q.vertex (q i)) z.val.val}
    let project : (Σ i : Fin 4,Row i) → Z := fun datum=>datum.2.val
    have projectInjective : Function.Injective project := by
      rintro ⟨i,zi⟩ ⟨j,zj⟩ matchZ
      have sameZ : zi.val=zj.val := matchZ
      have edgeI := zi.property
      have edgeJ : G.Adj (Q.vertex (q j)) zi.val.val.val := by
        rw [sameZ]
        exact zj.property
      have iEqJ : i=j := by
        by_contra distinct
        have different : q i≠q j := fun eq=>distinct (injective eq)
        rcases lt_or_gt_of_ne different with ij|ji
        · exact noShare (q i) (q j) ij (opposite i j) zi.val ⟨edgeI,edgeJ⟩
        exact noShare (q j) (q i) ji (opposite j i) zi.val ⟨edgeJ,edgeI⟩
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext sameZ)
    have score := Fintype.card_le_of_injective project projectInjective
    rw [Fintype.card_sigma,sum_four] at score
    have total := four_split G minimum P Q apart W
    have outside : fourSum (fun r=>outsideContacts (liftOutside P Q apart) (W r)) =
        fourSum (fun r=>Fintype.card (Row r)) := by
      unfold fourSum
      dsimp only
      rw [exterior_rows G P Q apart W 0,exterior_rows G P Q apart W 1,
        exterior_rows G P Q apart W 2,exterior_rows G P Q apart W 3]
    rw [outside] at total
    change 4*δ≤fourSum (fun i=>u (q i))+fourSum (fun i=>v (q i))+
      fourSum (fun r=>Fintype.card (Row r)) at total
    have b0 := cap (q 0)
    have b1 := cap (q 1)
    have b2 := cap (q 2)
    have b3 := cap (q 3)
    unfold fourSum at total score ⊢
    dsimp only at total score ⊢
    omega
  have l0 := selected (quad 0 1 2 3) (by decide +kernel) (by decide +kernel)
  have l1 := selected (quad 0 1 2 4) (by decide +kernel) (by decide +kernel)
  have r1 := selected (quad 1 4 5 6) (by decide +kernel) (by decide +kernel)
  have r2 := selected (quad 2 4 5 6) (by decide +kernel) (by decide +kernel)
  have r3 := selected (quad 3 4 5 6) (by decide +kernel) (by decide +kernel)
  change p≤u 0+u 1+u 2+u 3 at l0
  change p≤u 0+u 1+u 2+u 4 at l1
  change p≤u 1+u 4+u 5+u 6 at r1
  change p≤u 2+u 4+u 5+u 6 at r2
  change p≤u 3+u 4+u 5+u 6 at r3
  have bill := contacts_total G P Q apart standard
  change (∑ i : Fin 7,u i)≤p+7 at bill
  rw [sum_seven] at bill
  omega

#print axioms impossible
end Erdos556External.Odd39SixDetourDense
