module
import all C32DetachedRowCharge
import all Odd34FanPhysical
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C20Q3FanAcquire
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 14≤δ) (roof : p≤17)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) :
    ∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧
      (G.Adj (Q.vertex 0) z.val.val ∨ G.Adj (Q.vertex 3) z.val.val) := by
  classical
  by_contra! fails
  let Z := Exterior P Q apart
  let pick (i : Fin 2) : Fin 4 := if i=0 then 0 else 3
  have injective : Function.Injective pick := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [pick]
  have upper := CroppedUnorderedGapBudget.selected_injective G P Q apart standard pick injective
  have each (i : Fin 2) : δ≤ contacts P (Q.vertex (pick i))+5 := by
    let x : Outside P := ⟨Q.vertex (pick i),fun j=>apart j (pick i)⟩
    let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
    have sub : N⊆({b,c}:Finset Z) := by
      intro z member
      have hit := (Finset.mem_filter.mp member).2
      by_cases hb : z=b
      · simp [hb]
      by_cases hc : z=c
      · simp [hc]
      have bad := fails z hb hc
      by_cases zero : i=0
      · exact False.elim (bad.1 (by simpa [x,pick,zero] using hit))
      exact False.elim (bad.2 (by simpa [x,pick,zero] using hit))
    have cardN : N.card≤2 := by
      have bound := Finset.card_insert_le b ({c}:Finset Z)
      rw [Finset.card_singleton] at bound
      exact (Finset.card_le_card sub).trans bound
    have qCap : contacts Q x.val≤3 :=
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q (pick i)
    have lower := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at lower
    have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
    rw [outside] at lower
    change δ≤contacts P x.val+5
    omega
  have a := each 0
  have d := each 1
  have two : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
  rw [two,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at upper
  omega

#print axioms recruit
end Erdos556External.C20Q3FanAcquire
