module
import all Erdos556External.SeparatorGeometry


namespace Erdos556External.C47CutContactStock

open Erdos556 SimpleGraph OddWindows SeparatorGeometry

universe u
set_option autoImplicit false

theorem fresh {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
    (B C : (G.induce Dᶜ).ConnectedComponent) (separate : B≠C)
    (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (omitS : Finset D) (omitB : Finset B)
    (few : omitS.card+omitB.card<D.ncard) (stock : omitB.card<Nat.card B) :
    ∃ s : D, ∃ b : B, s∉omitS ∧ b∉omitB ∧ Contact B s b := by
  classical
  by_contra! absent
  let H := G.induce Dᶜ
  let eS : D ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let eB : B ↪ V := ⟨fun x => x.val.val,Subtype.val_injective.comp Subtype.val_injective⟩
  let Q : Set V := ↑(omitS.map eS ∪ omitB.map eB)
  have fewQ : Q.ncard<D.ncard := by
    have upper := Finset.card_union_le (omitS.map eS) (omitB.map eB)
    simp only [Finset.card_map] at upper
    rw [show Q.ncard=(omitS.map eS ∪ omitB.map eB).card from Set.ncard_coe_finset _]
    omega
  have remain : (omitB : Set B).ncard<(Set.univ : Set B).ncard := by
    rwa [Set.ncard_coe_finset,Set.ncard_univ]
  obtain ⟨b,_,outsideB⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard remain
  obtain ⟨c⟩ := C.connected_toSimpleGraph.nonempty
  have parts {x : V} (hx : x∈Q) : (∃ s∈omitS,eS s=x) ∨ (∃ b∈omitB,eB b=x) := by
    rcases Finset.mem_union.mp hx with left | right
    · exact Or.inl (Finset.mem_map.mp left)
    · exact Or.inr (Finset.mem_map.mp right)
  have bOutside : b.val.val∉Q := by
    intro h
    rcases parts h with ⟨s,_,eq⟩ | ⟨a,mem,eq⟩
    · exact b.val.property (eq ▸ s.property)
    · exact outsideB ((eB.injective eq) ▸ mem)
  have cOutside : c.val.val∉Q := by
    intro h
    rcases parts h with ⟨s,_,eq⟩ | ⟨a,_,eq⟩
    · exact c.val.property (eq ▸ s.property)
    · have same : a.val=c.val := Subtype.ext eq
      exact separate (a.property.symm.trans (same ▸ c.property))
  let J := G.induce Qᶜ
  let U : Set ↥(Qᶜ) := {v | ∃ hv : v.val∉D,(⟨v.val,hv⟩ : ↥(Dᶜ))∈B.supp}
  let x : ↥(Qᶜ) := ⟨b.val.val,bOutside⟩
  let y : ↥(Qᶜ) := ⟨c.val.val,cOutside⟩
  have xU : x∈U := ⟨b.val.property,b.property⟩
  have stable {v w : ↥(Qᶜ)} (visit : v∈U) (edge : J.Adj v w) : w∈U := by
    obtain ⟨off,side⟩ := visit
    have actual : G.Adj v.val w.val := edge
    by_cases inD : w.val∈D
    · let s : D := ⟨w.val,inD⟩
      let a : B := ⟨⟨v.val,off⟩,side⟩
      have offS : s∉omitS := fun h =>
        w.property (Finset.mem_union_left _ (Finset.mem_map_of_mem _ h))
      have offB : a∉omitB := fun h =>
        v.property (Finset.mem_union_right _ (Finset.mem_map_of_mem _ h))
      exact (absent s a offS offB actual.symm).elim
    have moved : H.Adj ⟨v.val,off⟩ ⟨w.val,inD⟩ := actual
    exact ⟨inD,(B.mem_supp_congr_adj moved).1 side⟩
  obtain ⟨_,placed⟩ := closed_side (minimal Q fewQ) U xU stable y
  exact separate (placed.symm.trans c.property)

structure Contacts {V : Type u} {G : SimpleGraph V} {D : Set V}
    (B : (G.induce Dᶜ).ConnectedComponent) (k : Nat) (forbidden : Finset D) where
  ports : Fin k ↪ D
  ends : Fin k ↪ B
  good : ∀ i,ports i∉forbidden
  touches : ∀ i,Contact B (ports i) (ends i)

private def append {S : Type u} {k : Nat} (f : Fin k ↪ S) (x : S) (new : ∀ i,f i≠x) : Fin (k+1) ↪ S where
  toFun := Fin.snoc f x
  inj' := by
    intro i j equal
    revert j equal
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro j
      refine Fin.lastCases (fun _ => rfl) (fun b => ?_) j
      intro equal
      exact (new b (by simpa using equal.symm)).elim
    intro j
    refine Fin.lastCases ?_ (fun b => ?_) j
    · intro equal
      exact (new a (by simpa using equal)).elim
    intro equal
    exact congrArg Fin.castSucc (f.injective (by simpa using equal))

private theorem append_prefix {S : Type u} {k : Nat} (f : Fin k ↪ S) (x : S)
    (new : ∀ i,f i≠x) (i : Fin k) : append f x new i.castSucc=f i := by
  change (show Fin (k+1) → S from Fin.snoc f x) i.castSucc = f i
  simp

private theorem append_last {S : Type u} {k : Nat} (f : Fin k ↪ S) (x : S)
    (new : ∀ i,f i≠x) : append f x new (Fin.last k)=x := by
  change (show Fin (k+1) → S from Fin.snoc f x) (Fin.last k) = x
  simp

theorem choose {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
    (B C : (G.induce Dᶜ).ConnectedComponent) (separate : B≠C)
    (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (forbidden : Finset D) {k : Nat} (room : forbidden.card+2*(k-1)<D.ncard) (size : k≤Nat.card B) :
    Nonempty (Contacts B k forbidden) := by
  classical
  induction k with
  | zero =>
    exact ⟨⟨⟨Fin.elim0,fun i => i.elim0⟩,⟨Fin.elim0, fun i => i.elim0⟩,fun i => i.elim0,fun i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨old⟩ := ih (by omega) (by omega)
    let ports := (Finset.univ : Finset (Fin k)).map old.ports
    let ends := (Finset.univ : Finset (Fin k)).map old.ends
    have pSize : ports.card=k := by simp [ports]
    have eSize : ends.card=k := by simp [ends]
    have fewer : (forbidden∪ports).card+ends.card<D.ncard := by
      have count := Finset.card_union_le forbidden ports
      omega
    obtain ⟨s,x,newP,newB,edge⟩ := fresh G D B C separate minimal (forbidden∪ports) ends fewer (by omega)
    have newS (i : Fin k) : old.ports i≠s := fun eq =>
      newP (Finset.mem_union_right _ (eq ▸ Finset.mem_map_of_mem old.ports (Finset.mem_univ i)))
    have newX (i : Fin k) : old.ends i≠x := fun eq =>
      newB (eq ▸ Finset.mem_map_of_mem old.ends (Finset.mem_univ i))
    refine ⟨⟨append old.ports s newS,append old.ends x newX,?_,?_⟩⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [append_last]
        exact fun hit => newP (Finset.mem_union_left _ hit)
      rw [append_prefix]
      exact old.good j
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [append_last,append_last]
      exact edge
    rw [append_prefix,append_prefix]
    exact old.touches j

#print axioms fresh
#print axioms choose
end Erdos556External.C47CutContactStock
