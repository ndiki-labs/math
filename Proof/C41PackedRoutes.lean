module
import all Erdos556External.RoutePathTransport
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

namespace Erdos556External.C41PackedRoutes

open SimpleGraph Erdos556.OddWindows Finset
open scoped BigOperators Classical
universe u
set_option autoImplicit false

theorem choose_pair {n total : Nat} (positive : 0<n) (left right : Fin n → Nat)
    (paid : (∑ i, (left i+right i))≤total) :
    ∃ i : Fin n,left i+right i≤total/n := by
  by_contra! absent
  have lower : (∑ _ : Fin n, (total/n+1)) ≤ ∑ i, (left i+right i) :=
    Finset.sum_le_sum fun i _ => by have := absent i; omega
  have tooLarge := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self (total/n))
  have numeric : (total/n+1)*n≤∑ i, (left i+right i) := by
    simpa [Nat.mul_comm,nsmul_eq_mul] using lower
  exact (not_le_of_gt tooLarge) (numeric.trans paid)

/-- Requiring every forbidden terminal as an additional source uses up its own
endpoint. The other sources therefore get distinct allowed endpoints. -/
theorem recruit {V : Type u} [Fintype V] {k : Nat} (G : SimpleGraph V)
    (P : Path G.Adj k) (D bad : Finset V) (subset : bad⊆D)
    (outside : ∀ i,P.vertex i∉D)
    (room : k+bad.card≤D.card)
    (connected : ∀ U : Set V,U.ncard<D.card → (G.induce Uᶜ).Connected) :
    ∃ (b : Fin k ↪ V) (paths : ∀ i,G.Walk (P.vertex i) (b i)),
      (∀ i,b i∈D ∧ b i∉bad ∧ (paths i).IsPath ∧
        (∀ j,P.vertex j∈(paths i).support → j=i) ∧
        (∀ w,w∈(paths i).support → w∈D → w=b i)) ∧
      ∀ i j,i≠j → ∀ w,w∈(paths i).support → w∉(paths j).support := by
  classical
  let Pset : Finset V := univ.image P.vertex
  let A := Pset∪bad
  let K := k+bad.card
  have disjoint : Disjoint Pset bad := by
    apply Finset.disjoint_left.mpr
    intro x hp hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact outside i (subset hb)
  have size : A.card=K := by
    rw [show A=Pset∪bad from rfl,Finset.card_union_of_disjoint disjoint]
    simp [Pset,K,Finset.card_image_of_injective _ P.injective]
  obtain ⟨a,b,paths,injA,injB,valid,apart⟩ := TwoTerminalRoutes.recruit G K
    (fun U small => connected U (lt_of_lt_of_le small room)) A D (by omega) room
  let f : Fin K → A := fun i => ⟨a i,(valid i).1⟩
  have all : Function.Surjective f := by
    apply ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩).2
    · intro i j same
      exact injA (congrArg Subtype.val same)
    simp [size]
  have comes (x : V) (hx : x∈A) : ∃ i,a i=x := by
    obtain ⟨i,hi⟩ := all ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have comesP (i : Fin k) : ∃ j,a j=P.vertex i :=
    comes _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  let g : Fin k → Fin K := fun i => Classical.choose (comesP i)
  have source (i : Fin k) : a (g i)=P.vertex i := Classical.choose_spec (comesP i)
  have injective : Function.Injective g := by
    intro i j same
    exact P.injective ((source i).symm.trans ((congrArg a same).trans (source j)))
  let ends : Fin k ↪ V := ⟨b ∘ g,injB.comp injective⟩
  let legs : ∀ i,G.Walk (P.vertex i) (ends i) := fun i => (source i) ▸ paths (g i)
  have transport {x y z : V} (same : x=y) (w : G.Walk x z) (ok : w.IsPath) :
      (same ▸ w : G.Walk y z).IsPath ∧ (same ▸ w : G.Walk y z).support=w.support := by
    subst y
    exact ⟨ok,rfl⟩
  have simple (i : Fin k) : (legs i).IsPath :=
    (transport (source i) (paths (g i)) (valid (g i)).2.2.1).1
  have support (i : Fin k) : (legs i).support=(paths (g i)).support :=
    (transport (source i) (paths (g i)) (valid (g i)).2.2.1).2
  refine ⟨ends,legs,?_,?_⟩
  · intro i
    refine ⟨(valid (g i)).2.1,?_,simple i,?_,?_⟩
    · intro badEnd
      obtain ⟨j,hj⟩ := comes (ends i) (Finset.mem_union_right _ badEnd)
      have isEnd : a j=b j := (valid j).2.2.2.2 _ (Walk.start_mem_support _) (hj.symm ▸ subset badEnd)
      have same : j=g i := injB (isEnd.symm.trans hj)
      have conflict : P.vertex i∈D := (source i).symm ▸ (same ▸ (hj.symm ▸ subset badEnd))
      exact outside i conflict
    · intro j hit
      rw [support] at hit
      have member : P.vertex j∈A :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      exact P.injective (((valid (g i)).2.2.2.1 _ hit member).trans (source i))
    · intro w hit member
      rw [support] at hit
      exact (valid (g i)).2.2.2.2 w hit member
  intro i j diff w hit
  rw [support] at hit ⊢
  exact apart (g i) (g j) (fun eq => diff (injective eq)) w hit

#print axioms choose_pair
#print axioms recruit
end Erdos556External.C41PackedRoutes
