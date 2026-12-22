module
import all Erdos556External.RootedWalkJoin
import all Erdos556External.ActualCoreComponents
import all Erdos556External.SeparatorGeometry

/-! Christian Hissibini. An end-region induction proves the rooted
minimum-degree path bound. Only the two prescribed ends are exempt. -/
namespace Erdos556External.RootedPathByDegree

open SimpleGraph RootedEndRegion RootedWalkJoin
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false
universe u

def Robust {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ D : Set V,D.ncard≤1 → (G.induce Dᶜ).Connected

private theorem connected_of_robust {V : Type u} {G : SimpleGraph V} (robust : Robust G) :
    G.Connected := by
  let D : Set V := ∅
  let f : (G.induce Dᶜ) →g G := {toFun := Subtype.val,map_rel' := fun h => h}
  apply (robust D (by simp [D])).map f
  intro v
  exact ⟨⟨v,by simp [D]⟩,rfl⟩

private theorem near_contact {V : Type u} [Finite V] {G : SimpleGraph V}
    (robust : Robust G) {x : V} {far : ↥(({x} : Set V)ᶜ)}
    (R : Region (G.induce ({x} : Set V)ᶜ) far) :
    ∃ v∈R.interior,G.Adj x v.val := by
  classical
  by_contra missing
  let D : Set V := {R.gate.val}
  let H := G.induce ({x} : Set V)ᶜ
  let J := G.induce Dᶜ
  let A : Set ↥(Dᶜ) := {v | ∃ h : v.val∈({x} : Set V)ᶜ, (⟨v.val,h⟩ : ↥(({x} : Set V)ᶜ))∈R.interior}
  obtain ⟨start,here⟩ := R.nonempty
  have startNotGate : start.val∉D := by
    intro same
    have h : start=R.gate := Subtype.ext (Set.mem_singleton_iff.1 same)
    exact R.gateOut (h ▸ here)
  have xNotGate : x∉D := by
    intro same
    exact R.gate.property (Set.mem_singleton_iff.2 ((Set.mem_singleton_iff.1 same).symm))
  let a : ↥(Dᶜ) := ⟨start.val,startNotGate⟩
  let b : ↥(Dᶜ) := ⟨x,xNotGate⟩
  have inhabited : a∈A := ⟨start.property,here⟩
  have stable {v w : ↥(Dᶜ)} (inside : v∈A) (edge : J.Adj v w) : w∈A := by
    obtain ⟨safe,member⟩ := inside
    have real : G.Adj v.val w.val := edge
    by_cases toX : w.val=x
    · have hit : G.Adj x v.val := by simpa only [toX] using real.symm
      exact False.elim (missing ⟨⟨v.val,safe⟩,member,hit⟩)
    have into : H.Adj ⟨v.val,safe⟩ ⟨w.val,toX⟩ := real
    rcases R.boundary ⟨v.val,safe⟩ member ⟨w.val,toX⟩ into with keep|gate
    · exact ⟨toX,keep⟩
    exact False.elim (w.property (Set.mem_singleton_iff.2 (congrArg Subtype.val gate)))
  have all := SeparatorGeometry.closed_side
    (robust D (by simp [D])) A inhabited stable b
  obtain ⟨notX,_⟩ := all
  exact notX (Set.mem_singleton _)

private theorem inner_degree {V : Type u} [Fintype V] {G : SimpleGraph V} {far : V}
    (R : Region G far) (x : R.territory) (inside : x.val∈R.interior) :
    degree G.Adj x.val=degree (G.induce R.territory).Adj x := by
  classical
  let lift (y : V) (adj : G.Adj x.val y) : R.territory :=
    ⟨y,by
      rcases R.boundary x.val inside y adj with interior|gate
      · exact Set.mem_insert_of_mem _ interior
      · exact Set.mem_insert_iff.2 (Or.inl gate)⟩
  let equivalence : {y : V // G.Adj x.val y} ≃ {y : R.territory // (G.induce R.territory).Adj x y} :=
    ⟨fun y => ⟨lift y.val y.property,y.property⟩,
      fun y => ⟨y.val.val,y.property⟩,fun _ => rfl,fun _ => rfl⟩
  exact Fintype.card_congr equivalence

private theorem degree_lt_order {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) :
    degree G.Adj v<Fintype.card V := by
  classical
  unfold TwoPathExtension.degree
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro surjective
  obtain ⟨w,same⟩ := surjective v
  exact G.irrefl (same ▸ w.property)

/-- A simple path between prescribed distinct vertices whose length
is at least the minimum degree of every other vertex, capped at n−1. -/
theorem rooted {V : Type u} [Fintype V] (G : SimpleGraph V) (robust : Robust G)
    {x y : V} (different : x≠y) {target : Nat} (fits : target<Fintype.card V)
    (minimum : ∀ v : V,v≠x → v≠y → target≤degree G.Adj v) :
    ∃ p : G.Walk x y,p.IsPath ∧ target≤p.length := by
  let claim (n : Nat) : Prop := ∀ (W : Type u) [Fintype W],Fintype.card W=n →
    ∀ (F : SimpleGraph W),Robust F → ∀ (s t : W),s≠t → ∀ r : Nat,r<n →
      (∀ v : W,v≠s → v≠t → r≤degree F.Adj v) → ∃ p : F.Walk s t,p.IsPath ∧ r≤p.length
  have prove (n : Nat) : claim n := by
    induction n using Nat.strong_induction_on with
    | ind n earlier =>
      intro W _ size F robust s t different r fits minimum
      classical
      by_cases small : r≤1
      · obtain ⟨p,simple⟩ := (connected_of_robust robust).exists_isPath s t
        have cardinal : p.length≠0 := by
          intro h
          have equal : p.getVert 0=p.getVert p.length := by rw [h]
          rw [p.getVert_zero,p.getVert_length] at equal
          exact different equal
        exact ⟨p,simple,by omega⟩
      let D : Set W := {s}
      let U := ↥(Dᶜ)
      let H := F.induce Dᶜ
      let far : U := ⟨t,Ne.symm different⟩
      have connected : H.Connected := robust D (by simp [D])
      have orderH : Fintype.card U+1=n := by
        have count : Nat.card U+1=Nat.card W := by
          simpa only [←Nat.card_eq_fintype_card,D,Set.ncard_singleton] using
            ActualCoreComponents.complement_order D
        simpa only [Nat.card_eq_fintype_card,size] using count
      have other : ∃ a : U,a≠far := by
        have count : ({far} : Set U).ncard<(Set.univ : Set U).ncard := by
          rw [Set.ncard_singleton,Set.ncard_univ,Nat.card_eq_fintype_card]
          omega
        obtain ⟨a,_,apart⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard count
        exact ⟨a,apart⟩
      obtain ⟨E⟩ := RootedEndRegion.recruit H far connected other
      let R := E.toRegion
      obtain ⟨near,nearIn,entrance⟩ := near_contact robust R
      let J := H.induce R.territory
      let a : R.territory := ⟨near,Set.mem_insert_of_mem _ nearIn⟩
      let b : R.territory := ⟨R.gate,Set.mem_insert _ _⟩
      have distinct : a≠b := by
        intro h
        have equal : near=R.gate := congrArg Subtype.val h
        apply R.gateOut
        rw [←equal]
        exact nearIn
      have lower (v : R.territory) (inner : v.val∈R.interior) :
          r-1≤degree J.Adj v := by
        have xOut : v.val.val≠s := v.val.property
        have yOut : v.val.val≠t := by
          intro h
          have same : v.val=far := Subtype.ext h
          apply R.farOut
          exact Eq.mp (congrArg (fun w : U => w∈R.interior) same) inner
        have min := minimum v.val.val xOut yOut
        have lost := ActualCoreComponents.degree_after_deletion F D v.val
        have same : degree H.Adj v.val=degree J.Adj v := by
          simpa only [TwoPathExtension.degree,←Nat.card_eq_fintype_card,J] using inner_degree R v inner
        have exactLost : degree F.Adj v.val.val≤degree H.Adj v.val+1 := by
          simpa only [TwoPathExtension.degree,←Nat.card_eq_fintype_card,H,show D.ncard=1 by simp [D]] using lost
        have lifted : degree F.Adj v.val.val≤degree J.Adj v+1 :=
          exactLost.trans (Nat.add_le_add_right same.le 1)
        omega
      have stock : r-1<Fintype.card R.territory :=
        (lower a nearIn).trans_lt (degree_lt_order J a)
      have sub : Fintype.card R.territory≤Fintype.card U :=
        Fintype.card_le_of_injective (fun v : R.territory => v.val) Subtype.val_injective
      have smaller : Fintype.card R.territory<n := by omega
      obtain ⟨inside,simpleInside,long⟩ :=
        earlier _ smaller R.territory rfl J E.robust a b distinct (r-1) stock
          (fun v _ notGate => lower v ((Set.mem_insert_iff.1 v.property).resolve_left
            (fun equal => notGate (Subtype.ext equal))))
      obtain ⟨tail,simpleTail⟩ := connected.exists_isPath R.gate far
      let inc : J →g H := {toFun := Subtype.val,map_rel' := fun h => h}
      let path : H.Walk near R.gate := inside.map inc
      have simplePath : path.IsPath := by
        change (inside.map inc).IsPath
        rw [Walk.isPath_def,Walk.support_map]
        exact List.Nodup.map (show Function.Injective inc from Subtype.val_injective)
          simpleInside.support_nodup
      have meet (w : U) (first : w∈path.support) (last : w∈tail.support) : w=R.gate := by
        change w∈(inside.map inc).support at first
        rw [Walk.support_map,List.mem_map] at first
        obtain ⟨v,_,rfl⟩ := first
        exact (Set.mem_insert_iff.1 v.property).resolve_right (tail_avoids R tail simpleTail _ last)
      let glued := path.append tail
      have gluedSimple : glued.IsPath := append_simple path tail simplePath simpleTail meet
      let lift : H →g F := {toFun := Subtype.val,map_rel' := fun h => h}
      let route : F.Walk near.val t := glued.map lift
      have native : route.IsPath := by
        change (glued.map lift).IsPath
        rw [Walk.isPath_def,Walk.support_map]
        exact List.Nodup.map (show Function.Injective lift from Subtype.val_injective)
          gluedSimple.support_nodup
      have fresh : s∉route.support := by
        intro member
        change s∈(glued.map lift).support at member
        rw [Walk.support_map,List.mem_map] at member
        obtain ⟨v,_,equals⟩ := member
        exact v.property (Set.mem_singleton_iff.2 equals)
      refine ⟨Walk.cons entrance route,?_,?_⟩
      · rw [Walk.isPath_def,Walk.support_cons]
        exact List.nodup_cons.2 ⟨fresh,native.support_nodup⟩
      have length : route.length=inside.length+tail.length := by
        simp only [route,Walk.length_map,glued,Walk.length_append,path]
      rw [Walk.length_cons,length]
      omega
  exact prove (Fintype.card V) V rfl G robust x y different target fits minimum

#check rooted
#print axioms rooted

end Erdos556External.RootedPathByDegree
