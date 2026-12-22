module
import all C12SevenBookCheck

namespace Erdos556External.C12Seven
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

open scoped Classical

theorem total {V : Type u} [Fintype V] {p n δ budget : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (7+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (F : Nat→V)
    (onP : ∀ a : Fin (p+1),F a.val=P.vertex a)
    (onQ : ∀ b : Fin 8,F (p+1+b.val)=Q.vertex b)
    (W : Fin n→V)
    (inner : (∑ a : Fin n,Fintype.card {b : Fin (p+9) // G.Adj (W a) (F b.val)})≤budget)
    (outer : ∀ z : ThreeSegmentFan.Exterior P Q apart,Fintype.card {a : Fin n // G.Adj (W a) z.val.val}≤1) :
    n*δ+1*(p+9)≤budget+1*Fintype.card V := by
  classical
  let Z := ThreeSegmentFan.Exterior P Q apart
  let inside (a : Fin n) := {b : Fin (p+9) // G.Adj (W a) (F b.val)}
  let sees (a : Fin n) (z : Z) := G.Adj (W a) z.val.val
  let outside (a : Fin n) := {z : Z // sees a z}
  have each (a : Fin n) : δ≤Fintype.card (inside a)+Fintype.card (outside a) := by
    let send : (inside a ⊕ outside a)→{v : V // G.Adj (W a) v}
      | .inl b=>⟨F b.val.val,b.property⟩
      | .inr z=>⟨z.val.val.val,z.property⟩
    have onto : Function.Surjective send := by
      rintro ⟨x,hx⟩
      by_cases hp : ∃ j,P.vertex j=x
      · obtain ⟨j,rfl⟩ := hp
        let b : Fin (p+9) := ⟨j.val,by omega⟩
        refine ⟨.inl ⟨b,?_⟩,?_⟩
        · change G.Adj (W a) (F j.val)
          rwa [onP]
        exact Subtype.ext (onP j)
      by_cases hq : ∃ j,Q.vertex j=x
      · obtain ⟨j,rfl⟩ := hq
        let b : Fin (p+9) := ⟨p+1+j.val,by omega⟩
        refine ⟨.inl ⟨b,?_⟩,?_⟩
        · change G.Adj (W a) (F (p+1+j.val))
          rwa [onQ]
        exact Subtype.ext (onQ j)
      let z : Z := ⟨⟨x,fun j e=>hp ⟨j,e⟩⟩,fun j e=>hq ⟨j,congrArg Subtype.val e⟩⟩
      exact ⟨.inr ⟨z,hx⟩,rfl⟩
    have card := Fintype.card_le_of_surjective send onto
    rw [Fintype.card_sum] at card
    exact (minimum _).trans card
  let A := Σ a : Fin n,{z : Z // sees a z}
  let B := Σ z : Z,{a : Fin n // sees a z}
  let swap : A ≃ B :=
    ⟨fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,
      fun _=>rfl,fun _=>rfl⟩
  have count := Fintype.card_congr swap
  dsimp only [A,B] at count
  rw [Fintype.card_sigma,Fintype.card_sigma] at count
  have sumZ := Finset.sum_le_sum (s:=(Finset.univ : Finset Z)) (fun z _=>outer z)
  rw [←count,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sumZ
  have rows := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun a _=>each a)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at rows
  have order := Even47DetourIncidence.split_order G P Q apart
  change Fintype.card V=p+7+2+Fintype.card Z at order
  have paid : n*δ≤budget+Fintype.card Z*1 := rows.trans (Nat.add_le_add inner sumZ)
  omega


#print axioms total
end Erdos556External.C12Seven
