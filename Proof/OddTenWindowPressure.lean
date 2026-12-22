module
import all Erdos556External.Even47DetourIncidence
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.OddTenWindowPressure
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem pressure {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (R : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠R.vertex j)
    (absent : ¬Extends P) :
    2*(contacts P (R.vertex 0)-3)+contacts P (R.vertex 4)≤p+1 := by
  classical
  let A := {i : Fin (p+1) // G.Adj (R.vertex 0) (P.vertex i)}
  let B := {i : Fin (p+1) // G.Adj (R.vertex 4) (P.vertex i)}
  let Good := {i : A // i.val.val+5≤p}
  have separated (i j : A) (adjacent : i.val.val+1=j.val.val) : False :=
    absent (CommonNeighborExtension.consecutive (fun _ _ edge=>edge.symm) P (R.vertex 0)
      (fun i=>apart i 0) i.val j.val adjacent i.property j.property)
  let window (i : A) : Good ⊕ Fin 3 :=
    if early : i.val.val+5≤p then .inl ⟨i,early⟩
    else .inr ⟨(p-i.val.val)/2,by have bound:=i.val.isLt;omega⟩
  have windowOnce : Function.Injective window := by
    intro i j same
    unfold window at same
    split at same <;> split at same <;> rename_i ii jj
    · exact congrArg Subtype.val (Sum.inl.inj same)
    · contradiction
    · contradiction
    have band : (p-i.val.val)/2=(p-j.val.val)/2 :=
      congrArg (fun k : Fin 3=>k.val) (Sum.inr.inj same)
    have low := i.val.isLt
    have high := j.val.isLt
    have choices : i.val.val=j.val.val ∨ i.val.val+1=j.val.val ∨ j.val.val+1=i.val.val := by omega
    rcases choices with eq|near|near
    · exact Subtype.ext (Fin.ext eq)
    · exact (separated i j near).elim
    exact (separated j i near).elim
  have windowCount := Fintype.card_le_of_injective window windowOnce
  rw [Fintype.card_sum,Fintype.card_fin] at windowCount
  let target (i : Good) (gap : Fin 2) : Fin (p+1) := ⟨i.val.val.val+4+gap.val,by
    have room:=i.property
    have bit:=gap.isLt
    omega⟩
  have noHit (i : Good) (gap : Fin 2) : ¬G.Adj (R.vertex 4) (P.vertex (target i gap)) := by
    intro hit
    have gapBound := gap.isLt
    have total : (target i gap).val=i.val.val.val+4+gap.val := rfl
    exact absent (bridge_detour P R apart i.val.val (target i gap)
      (by omega) (by omega) (by omega) i.val.property.symm hit)
  let send : (Good × Fin 2) ⊕ B → Fin (p+1) :=
    Sum.elim (fun x=>target x.1 x.2) Subtype.val
  have sendOnce : Function.Injective send := by
    intro x y same
    rcases x with ⟨i,a⟩|i <;> rcases y with ⟨j,b⟩|j
    · change target i a=target j b at same
      have eq := congrArg Fin.val same
      change i.val.val.val+4+a.val=j.val.val.val+4+b.val at eq
      have aa := a.isLt
      have bb := b.isLt
      have choices : i.val.val.val=j.val.val.val ∨ i.val.val.val+1=j.val.val.val ∨
          j.val.val.val+1=i.val.val.val := by omega
      rcases choices with hit|near|near
      · have bit : a.val=b.val := by omega
        have first : i=j := Subtype.ext (Subtype.ext (Fin.ext hit))
        have pair : (i,a)=(j,b) := Prod.ext first (Fin.ext bit)
        exact congrArg Sum.inl pair
      · exact (separated i.val j.val near).elim
      exact (separated j.val i.val near).elim
    · change target i a=j.val at same
      exact (noHit i a (by rw [same];exact j.property)).elim
    · change i.val=target j b at same
      exact (noHit j b (by rw [←same];exact i.property)).elim
    exact congrArg Sum.inr (Subtype.ext same)
  have total := Fintype.card_le_of_injective send sendOnce
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at total
  change 2*(Fintype.card A-3)+Fintype.card B≤p+1
  omega

theorem select {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 11) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) :
    ∃ h : Nat,∃ room : h+3≤10,
      fourSum (fun i : Fin 4=>contacts P (firstRows Q h room i))≤(4*p+40)/9 := by
  classical
  let u (i : Fin 11) := contacts P (Q.vertex i)
  have total := contacts_total G P Q apart absent
  change (∑ i : Fin 11,u i)≤p+11 at total
  have all : (Finset.univ : Finset (Fin 11))={0,1,2,3,4,5,6,7,8,9,10} := by decide
  rw [all] at total
  simp at total
  let R : Path G.Adj 5 := Q.window (D:=4) ⟨3,by decide⟩
  have ordinary := pressure G P R (fun i j=>apart i _) absent
  change 2*(u 3-3)+u 7≤p+1 at ordinary
  by_contra! missing
  have w0 := missing 0 (by decide)
  have w3 := missing 3 (by decide)
  have w4 := missing 4 (by decide)
  have w7 := missing 7 (by decide)
  change (4*p+40)/9<u 0+u 1+u 2+u 3 at w0
  change (4*p+40)/9<u 3+u 4+u 5+u 6 at w3
  change (4*p+40)/9<u 4+u 5+u 6+u 7 at w4
  change (4*p+40)/9<u 7+u 8+u 9+u 10 at w7
  omega

#print axioms select
end Erdos556External.OddTenWindowPressure
