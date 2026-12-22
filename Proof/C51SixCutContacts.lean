module
import all Erdos556External.SeparatorGeometry
import all Erdos556.IndexedPaths
import all C51SixShortNativePaths

/-! A minimum cut supplies fresh contacts on either side. Three disjoint
contacts suffice to find a component route with at least two edges. -/
namespace Erdos556External.C51SixCutContacts

open Erdos556 SimpleGraph OddWindows SeparatorGeometry

universe u
set_option autoImplicit false

private theorem fresh {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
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

theorem route {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
    (B C : (G.induce Dᶜ).ConnectedComponent) (separate : B≠C)
    (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    {δ : Nat} (removed : 4<D.ncard) (degree : 2≤δ) (bsize : Nat.card B<6*δ)
    (minimum : ∀ x : B,δ≤@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj x) :
    ∃ (s t : D) (b c : B),s≠t ∧ Contact B s b ∧ Contact B t c ∧
      ∃ q : Nat,2≤q ∧ q≤14 ∧ Nonempty (ComponentPath B.toSimpleGraph q b c) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨b₀⟩ := B.connected_toSimpleGraph.nonempty
  have stock : 3≤Nat.card B := by
    have high := minimum b₀
    have low := degree_below_order B.toSimpleGraph b₀
    omega
  obtain ⟨s₁,b₁,_,_,edge₁⟩ := fresh G D B C separate minimal ∅ ∅ (by simp only [Finset.card_empty];omega) (by simp only [Finset.card_empty];omega)
  obtain ⟨s₂,b₂,ns₂,nb₂,edge₂⟩ := fresh G D B C separate minimal {s₁} {b₁}
    (by simp only [Finset.card_singleton];omega) (by simp only [Finset.card_singleton];omega)
  have s21 : s₂≠s₁ := by simpa using ns₂
  have b21 : b₂≠b₁ := by simpa using nb₂
  obtain ⟨s₃,b₃,ns₃,nb₃,edge₃⟩ := fresh G D B C separate minimal {s₁,s₂} {b₁,b₂}
    (by rw [Finset.card_pair s21.symm,Finset.card_pair b21.symm];omega)
    (by rw [Finset.card_pair b21.symm];omega)
  have s31 : s₃≠s₁ := fun h => ns₃ (by simp [h])
  have s32 : s₃≠s₂ := fun h => ns₃ (by simp [h])
  have b31 : b₃≠b₁ := fun h => nb₃ (by simp [h])
  have b32 : b₃≠b₂ := fun h => nb₃ (by simp [h])
  have find (x y : B) (different : x≠y) (nonedge : ¬B.toSimpleGraph.Adj x y) :
      ∃ q : Nat,2≤q ∧ q≤14 ∧ Nonempty (ComponentPath B.toSimpleGraph q x y) := by
    have dense : Fintype.card B<6*δ := by rw [←Nat.card_eq_fintype_card];omega
    obtain ⟨q,upper,P,first,last⟩ :=
      C51SixShortNativePaths.between B.toSimpleGraph minimum dense B.connected_toSimpleGraph x y
    have lower : 2≤q := by
      by_contra! small
      have casesQ : q=0 ∨ q=1 := by omega
      rcases casesQ with rfl | rfl
      · exact different (first.symm.trans last)
      · exact nonedge (by simpa only [first,last] using P.step ⟨0,by decide⟩)
    exact ⟨q,lower,upper,⟨⟨P,first,last⟩⟩⟩
  by_cases e12 : B.toSimpleGraph.Adj b₁ b₂
  · by_cases e13 : B.toSimpleGraph.Adj b₁ b₃
    · by_cases e23 : B.toSimpleGraph.Adj b₂ b₃
      · let simple : Erdos556Splices.Simple B.toSimpleGraph.Adj [b₁,b₃,b₂] :=
          ⟨by simp [b31.symm,b21.symm,b32],.cons e13 (.cons e23.symm (.single b₂))⟩
        let P := IndexedPaths.ofList [b₁,b₃,b₂] simple (rfl : [b₁,b₃,b₂].length=2+1)
        exact ⟨s₁,s₂,b₁,b₂,s21.symm,edge₁,edge₂,2,by decide,by decide,⟨⟨P,rfl,rfl⟩⟩⟩
      · exact ⟨s₂,s₃,b₂,b₃,s32.symm,edge₂,edge₃,find b₂ b₃ b32.symm e23⟩
    · exact ⟨s₁,s₃,b₁,b₃,s31.symm,edge₁,edge₃,find b₁ b₃ b31.symm e13⟩
  · exact ⟨s₁,s₂,b₁,b₂,s21.symm,edge₁,edge₂,find b₁ b₂ b21.symm e12⟩

theorem paired {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
    (B C : (G.induce Dᶜ).ConnectedComponent) (separate : B≠C)
    (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    {δ : Nat} (removed : 4<D.ncard) (bsize : Nat.card B<6*δ)
    (bStock : 2≤Nat.card B) (cStock : 2≤Nat.card C)
    (minimum : ∀ x : B,δ≤@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj x) :
    ∃ (s t : D) (a b : C) (x y : B),s≠t ∧ a≠b ∧ Contact C s a ∧ Contact C t b ∧
      Contact B s x ∧ Contact B t y ∧
      ∃ q : Nat,1≤q ∧ q≤14 ∧ Nonempty (ComponentPath B.toSimpleGraph q x y) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  have twos : ∃ s t : D,s≠t := by
    by_contra! same
    have upper := Fintype.card_le_of_injective (fun _ : D => ()) (fun x y _ => same x y)
    have limit : Fintype.card D≤1 := by simpa using upper
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at limit
    omega
  have robust (U : Set V) (tiny : U.ncard≤1) := minimal U (by omega)
  have left := meets_minimum_cut G D C B separate.symm minimal
  have right := meets_minimum_cut G D B C separate minimal
  have leftOff := contacts_avoid_one G D C B separate.symm cStock robust
  have rightOff := contacts_avoid_one G D B C separate bStock robust
  obtain ⟨s,t,st,⟨a,b,sa,tb,dab⟩,⟨x,y,sx,ty,dxy⟩⟩ :=
    pair_on_both_sides (Contact C) (Contact B) twos left right leftOff rightOff
  have dense : Fintype.card B<6*δ := by rwa [←Nat.card_eq_fintype_card]
  obtain ⟨q,hi,P,starts,ends⟩ :=
    C51SixShortNativePaths.between B.toSimpleGraph minimum dense B.connected_toSimpleGraph x y
  have low : 1≤q := by
    by_contra! small
    have zero : q=0 := by omega
    subst q
    exact dxy (starts.symm.trans ends)
  exact ⟨s,t,a,b,x,y,st,dab,sa,tb,sx,ty,q,low,hi,⟨⟨P,starts,ends⟩⟩⟩

#print axioms route
#print axioms paired
end Erdos556External.C51SixCutContacts
