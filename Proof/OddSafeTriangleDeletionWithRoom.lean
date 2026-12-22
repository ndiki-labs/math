module
public meta import Lean.PrivateName
import all OddSevenCycleLossTwo

namespace Erdos556External.OddSafeTriangleDeletionWithRoom
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false

macro "lossExcluding%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddSevenCycleLossTwo
    `Erdos556External.OddSevenCycleLossTwo.degree_after_deletion_excluding))

private theorem path_contacts_le {V : Type} {p : Nat} (G : SimpleGraph V) (D : Set V)
    (P : Path (G.induce Dᶜ).Adj (p+1)) (z : V)
    (free : ∀ x y w,G.Adj x y → G.Adj x w → ¬G.Adj y w) :
    Fintype.card {i : Fin (p+1) // G.Adj z (P.vertex i).val}≤(p+2)/2 := by
  classical
  let A := {i : Fin (p+1) // G.Adj z (P.vertex i).val}
  let pair (a : A) : Fin ((p+2)/2) := ⟨a.val.val/2,by have h:=a.val.isLt;omega⟩
  have once : Function.Injective pair := by
    intro a b equal
    have hit : a.val.val/2=b.val.val/2 := congrArg Fin.val equal
    rcases lt_trichotomy a.val.val b.val.val with left|same|right
    · have endpt : a.val.val+1=b.val.val := by omega
      let j : Fin p := ⟨a.val.val,by have h:=b.val.isLt;omega⟩
      have first : j.castSucc=a.val := Fin.ext rfl
      have second : j.succ=b.val := Fin.ext endpt
      have edge : (G.induce Dᶜ).Adj (P.vertex j.castSucc) (P.vertex j.succ) := P.step j
      rw [first,second] at edge
      exact False.elim (free z _ _ a.property b.property edge)
    · exact Subtype.ext (Fin.ext same)
    have endpt : b.val.val+1=a.val.val := by omega
    let j : Fin p := ⟨b.val.val,by have h:=a.val.isLt;omega⟩
    have first : j.castSucc=b.val := Fin.ext rfl
    have second : j.succ=a.val := Fin.ext endpt
    have edge : (G.induce Dᶜ).Adj (P.vertex j.castSucc) (P.vertex j.succ) := P.step j
    rw [first,second] at edge
    exact False.elim (free z _ _ b.property a.property edge)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pair once

theorem remove {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (D : Set V)
    (three : D.ncard=3) {z a b : V} (zIn : z∈D) (aIn : a∈D) (bIn : b∈D)
    (za : z≠a) (zb : z≠b) (edgeAB : G.Adj a b)
    (free : ∀ x y w,G.Adj x y → G.Adj x w → ¬G.Adj y w)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path (G.induce Dᶜ).Adj (p+1)) (roomDegree : 3+(p+2)/2<δ) :
    ∃ v : ↥(Dᶜ), (∀ i,P.vertex i≠v) ∧
      ∀ E : Set ↥(Dᶜ), E={v} → ∀ x : ↥(Eᶜ),
        δ-2≤degree ((G.induce Dᶜ).induce Eᶜ).Adj x := by
  classical
  let H := G.induce Dᶜ
  let A := {i : Fin (p+1) // G.Adj z (P.vertex i).val}
  let B := {x : V // G.Adj z x}
  have room : ∃ v : ↥(Dᶜ),G.Adj z v.val ∧ ∀ i,P.vertex i≠v := by
    by_contra! blocked
    let send (w : B) : D ⊕ A :=
      if present : w.val∈D then .inl ⟨w.val,present⟩
      else .inr (let b : ↥(Dᶜ) := ⟨w.val,present⟩
        let found := blocked b w.property
        ⟨Classical.choose found,by
          have eq := Classical.choose_spec found
          exact congrArg Subtype.val eq ▸ w.property⟩)
    let forget : D⊕A→V := Sum.elim Subtype.val (fun i=>(P.vertex i.val).val)
    have identity (w : B) : forget (send w)=w.val := by
      unfold send
      split_ifs with present
      · rfl
      exact congrArg Subtype.val (Classical.choose_spec (blocked ⟨w.val,present⟩ w.property))
    have once : Function.Injective send := fun u v same=>
      Subtype.ext ((identity u).symm.trans ((congrArg forget same).trans (identity v)))
    have counts := Fintype.card_le_of_injective send once
    rw [Fintype.card_sum,Set.fintypeCard_eq_ncard,three] at counts
    have paths := path_contacts_le G D P z free
    have many := minimum z
    change δ≤Fintype.card B at many
    change Fintype.card A≤(p+2)/2 at paths
    omega
  obtain ⟨v,neighbor,fresh⟩ := room
  refine ⟨v,fresh,?_⟩
  intro E onePoint x
  change δ-2≤degree (H.induce Eᶜ).Adj x
  have regained (y : ↥(Dᶜ)) (miss : ¬G.Adj y.val z) : δ-1≤degree H.Adj y := by
    have cover : ∃ w∈D, z≠w ∧ ¬G.Adj y.val w := by
      by_cases seesA : G.Adj y.val a
      · exact ⟨b,bIn,zb,fun seesB=>free _ _ _ seesA seesB edgeAB⟩
      exact ⟨a,aIn,za,seesA⟩
    obtain ⟨w,within,distinct,missing⟩ := cover
    let F : Set V := {z,w}
    have contained : F⊆D := by
      intro t mem
      rcases (show t=z ∨ t=w by simpa [F] using mem) with rfl|rfl
      · exact zIn
      exact within
    have countF : F.ncard=2 := Set.ncard_pair distinct
    have lost := (lossExcluding%) G D F y contained (by
      intro t mem
      rcases (show t=z ∨ t=w by simpa [F] using mem) with rfl|rfl
      · exact miss
      exact missing)
    have floor := minimum y.val
    change degree G.Adj y.val≤degree H.Adj y+(D.ncard-F.ncard) at lost
    omega
  have countE : E.ncard=1 := by rw [onePoint,Set.ncard_singleton]
  by_cases touches : H.Adj x.val v
  · have miss : ¬G.Adj x.val.val z := by
      intro same
      exact free z _ _ same.symm neighbor touches
    have more := regained x.val miss
    have lost := degree_after_deletion H E x
    change degree H.Adj x.val≤degree (H.induce Eᶜ).Adj x+E.ncard at lost
    omega
  have lost := (lossExcluding%) H E E x (fun _ h=>h) (by
    intro t mem
    rcases (show t=v by simpa [onePoint] using mem) with rfl
    exact touches)
  have oneAbsent : ∃ u∈D,¬G.Adj x.val.val u := by
    by_cases atA : G.Adj x.val.val a
    · exact ⟨b,bIn,fun atB=>free _ _ _ atA atB edgeAB⟩
    exact ⟨a,aIn,atA⟩
  obtain ⟨u,uIn,noU⟩ := oneAbsent
  let U : Set V := {u}
  have inside : U⊆D := by
    intro w hw
    rcases (show w=u by simpa [U] using hw) with rfl
    exact uIn
  have sizeU : U.ncard=1 := Set.ncard_singleton u
  have old := (lossExcluding%) G D U x.val inside (by
    intro w hw
    rcases (show w=u by simpa [U] using hw) with rfl
    exact noU)
  have floor := minimum x.val.val
  change degree G.Adj x.val.val≤degree H.Adj x.val+(D.ncard-U.ncard) at old
  change degree H.Adj x.val≤degree (H.induce Eᶜ).Adj x+(E.ncard-E.ncard) at lost
  omega

#print axioms remove
end Erdos556External.OddSafeTriangleDeletionWithRoom
