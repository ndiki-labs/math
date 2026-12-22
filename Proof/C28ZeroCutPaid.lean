module
import all C28ZeroCutCycle
import all EvenSeparatorDeficit
import all Erdos556External.ExteriorBlockReduction

namespace Erdos556External.C28ZeroCutPaid
open RamseyC9 Even47Numerics
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem full_cross {V : Type u} {n : Nat} (G : SimpleGraph V)
    (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y)) (A S : List V)
    (zero : EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed)=0) :
    ∀ a∈A,∀ s∈S,G.Adj a s := by
  intro a aMem s sMem
  by_contra miss
  have absent : ¬ambient.Adj (embed s) (embed a) := fun edge=>miss ((relation s a).mpr edge).symm
  have sImage : embed s∈(S.map embed).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,sMem,rfl⟩)
  have aImage : embed a∈EvenSeparatorInsertion.missed ambient (A.map embed).toFinset (embed s) :=
    EvenSeparatorInsertion.missed_iff.mpr
      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,aMem,rfl⟩),absent⟩
  have positive : 0<(EvenSeparatorInsertion.missed ambient (A.map embed).toFinset (embed s)).card :=
    Finset.card_pos.mpr ⟨embed a,aImage⟩
  have weight := Finset.single_le_sum (f:=fun v=>
    (EvenSeparatorInsertion.missed ambient (A.map embed).toFinset v).card)
    (fun _ _=>Nat.zero_le _) sImage
  unfold EvenSeparatorDeficit.deficit at zero
  omega

private theorem shore_min {V : Type u} [Fintype V] (G : SimpleGraph V) (A S B : Finset V)
    (sSize : S.card=16) (cover : ∀ x : V,x∈A ∨ x∈S ∨ x∈B)
    (split : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (minCore : ∀ x,22≤TwoPathExtension.degree G.Adj x) (b : ↥B) :
    6≤TwoPathExtension.degree (G.induce (B : Set V)).Adj b := by
  classical
  let H := G.induce (B : Set V)
  let send (v : {v // G.Adj b.val v}) : ↥S ⊕ {v : ↥B // H.Adj b v} :=
    if h : v.val∈S then Sum.inl ⟨v.val,h⟩ else
      Sum.inr ⟨⟨v.val,by
        rcases cover v.val with a|s|stored
        · exact (split _ a _ b.property v.property.symm).elim
        · exact (h s).elim
        exact stored⟩,v.property⟩
  let forget : (↥S ⊕ {v : ↥B // H.Adj b v}) → V :=
    Sum.elim Subtype.val (fun v=>v.val.val)
  have recover (v : {v // G.Adj b.val v}) : forget (send v)=v.val := by
    unfold send
    split_ifs <;> rfl
  have one : Function.Injective send := by
    intro x y eq
    exact Subtype.ext ((recover x).symm.trans ((congrArg forget eq).trans (recover y)))
  have room := Fintype.card_le_of_injective send one
  rw [Fintype.card_sum,Fintype.card_coe] at room
  change TwoPathExtension.degree G.Adj b.val ≤
    S.card+TwoPathExtension.degree H.Adj b at room
  change 6≤TwoPathExtension.degree H.Adj b
  have minB := minCore b.val
  omega

theorem cycle_of_zero {V : Type u} [Fintype V] {n : Nat} (G : SimpleGraph V)
    (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (A S B : List V) (once : (A++S++B).Nodup) (cover : ∀ x : V,x∈A++S++B)
    (split : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (minimum : ∀ x,22≤TwoPathExtension.degree G.Adj x)
    (connected : ∀ D : Set V,D.ncard<16 → (G.induce Dᶜ).Connected)
    (aSize : A.length=12) (sSize : S.length=16) (bLo : 16≤B.length) (bHi : B.length<96)
    (zero : EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed)=0) :
    ExteriorBlockReduction.ContainsExact ambient 28 := by
  classical
  obtain ⟨left,onceB,noB⟩ := List.nodup_append.mp once
  obtain ⟨onceA,onceS,noS⟩ := List.nodup_append.mp left
  have aCard := List.toFinset_card_of_nodup onceA
  have sCard := List.toFinset_card_of_nodup onceS
  have bCard := List.toFinset_card_of_nodup onceB
  have disjAS : Disjoint A.toFinset S.toFinset :=
    Finset.disjoint_left.mpr (fun a hA hS=>noS a (List.mem_toFinset.mp hA) a (List.mem_toFinset.mp hS) rfl)
  have disjAB : Disjoint A.toFinset B.toFinset :=
    Finset.disjoint_left.mpr (fun a hA hB=>
      noB a (List.mem_append_left _ (List.mem_toFinset.mp hA)) a (List.mem_toFinset.mp hB) rfl)
  have disjSB : Disjoint S.toFinset B.toFinset :=
    Finset.disjoint_left.mpr (fun s hS hB=>
      noB s (List.mem_append_right _ (List.mem_toFinset.mp hS)) s (List.mem_toFinset.mp hB) rfl)
  have cover' (x : V) : x∈A.toFinset ∨ x∈S.toFinset ∨ x∈B.toFinset := by
    simpa only [List.mem_toFinset,List.mem_append,or_assoc] using cover x
  have split' (x : V) (hx : x∈A.toFinset) (y : V) (hy : y∈B.toFinset) : ¬G.Adj x y :=
    split x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  have cross (x : V) (hx : x∈A.toFinset) (y : V) (hy : y∈S.toFinset) : G.Adj x y :=
    full_cross G ambient embed relation A S zero x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)
  obtain ⟨f,inj,edges⟩ := C28ZeroCutCycle.cycle G A.toFinset S.toFinset B.toFinset
    (aCard.trans aSize) (sCard.trans sSize) (by rw [bCard];exact bLo) (by rw [bCard];exact bHi)
    disjAS disjAB disjSB cover' split' cross connected
    (shore_min G A.toFinset S.toFinset B.toFinset (sCard.trans sSize) cover' split' minimum)
  refine ⟨embed ∘ f,embed.injective.comp inj,fun i=>(relation _ _).mp ?_⟩
  have nextEq : Erdos556.next i=i+1 := by apply Fin.ext; rfl
  rw [nextEq]
  exact edges i

theorem bound {V : Type u} [Fintype V] {n capB : Nat} (G : SimpleGraph V)
    (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (A S B : List V) (once : (A++S++B).Nodup) (cover : ∀ x : V,x∈A++S++B)
    (split : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (minimum : ∀ x,22≤TwoPathExtension.degree G.Adj x)
    (connected : ∀ D : Set V,D.ncard<16 → (G.induce Dᶜ).Connected)
    (aSize : A.length=12) (sSize : S.length=16) (bLo : 16≤B.length) (bHi : B.length<96)
    (right : ambient.edgeCountIn (S.map embed++B.map embed)≤capB)
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 28) :
    ambient.edgeCountIn (A.map embed++S.map embed++B.map embed)≤
      capB+pairs (A.length+S.length)-pairs S.length-1 := by
  have charge : 0<EvenSeparatorDeficit.deficit ambient (A.map embed) (S.map embed) := by
    by_contra! h
    exact avoid (cycle_of_zero G ambient embed relation A S B once cover split minimum
      connected aSize sSize bLo bHi (by omega))
  have onceMapped : (A.map embed++S.map embed++B.map embed).Nodup := by
    simpa only [List.map_append] using once.map embed.injective
  have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈B.map embed) : ¬ambient.Adj x y := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    exact fun edge=>split u hu v hv ((relation u v).mpr edge)
  simpa only [List.length_append,List.length_map,Nat.zero_add] using
    EvenSeparatorDeficit.bound ambient _ _ _ onceMapped cross right charge

#print axioms cycle_of_zero
#print axioms bound
end Erdos556External.C28ZeroCutPaid
