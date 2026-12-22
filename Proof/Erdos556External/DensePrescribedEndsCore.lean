module
import all Erdos556External.ActualCoreComponents
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Erdos556External.InitialHereditaryCore
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini. A strict quadratic edge surplus survives
deleting any vertex below the degree needed for panconnectivity. -/
namespace Erdos556External.DensePrescribedEndsCore

open SimpleGraph TwoPathExtension
set_option autoImplicit false
universe u

structure DenseCore {V : Type u} (G : SimpleGraph V) (length : Nat) where
  carrier : Type u
  finite : Fintype carrier
  embed : carrier ↪ V
  room : length < @Fintype.card carrier finite
  minimum : ∀ w : carrier,@Fintype.card carrier finite+2≤
    2*(@degree carrier finite (G.comap embed).Adj w)

/-- The dense core is induced in the original graph through an
injective vertex map. Its order is strictly larger than the target. -/
theorem recruit {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {length : Nat} (dense : (Fintype.card V+2)^2+length^2<4*G.edgeFinset.card) :
    Nonempty (DenseCore G length) := by
  let claim (n : Nat) : Prop := ∀ (W : Type u) [Fintype W],Fintype.card W=n →
    ∀ (F : SimpleGraph W) [DecidableRel F.Adj],(n+2)^2+length^2<4*F.edgeFinset.card →
      Nonempty (DenseCore F length)
  have prove (n : Nat) : claim n := by
    induction n using Nat.strong_induction_on with
    | ind n smaller =>
      intro W _ size F _ dense
      classical
      have edges : F.edgeFinset.card≤Nat.choose n 2 := by
        rw [←size]
        exact F.card_edgeFinset_le_card_choose_two
      have twice := Nat.mul_le_mul_left 2 edges
      rw [InitialHereditaryCore.choose_twice] at twice
      have norm : 2*F.edgeFinset.card≤n^2 := by
        have product := Nat.mul_le_mul_left n (show n-1≤n by omega)
        simpa only [pow_two] using twice.trans product
      have exactFits : length<n := by
        by_contra! little
        have second := Nat.mul_le_mul little little
        have first := Nat.mul_le_mul (Nat.le_add_right n 2) (Nat.le_add_right n 2)
        simp only [←pow_two] at first second
        omega
      by_cases already : ∀ w : W,n+2≤2*degree F.Adj w
      · have minimum : ∀ w : W,Fintype.card W+2≤
          2*degree (F.comap (Function.Embedding.refl W)).Adj w := by
          intro w
          have identity : F.comap (Function.Embedding.refl W)=F := by
            ext a b
            rfl
          rw [size,identity]
          simpa only [TwoPathExtension.degree,←Nat.card_eq_fintype_card] using already w
        have enough : length<Fintype.card W := by rw [size];exact exactFits
        exact ⟨⟨W,inferInstance,Function.Embedding.refl W,enough,minimum⟩⟩
      obtain ⟨v,low⟩ : ∃ w : W,2*degree F.Adj w<n+2 := by push_neg at already;exact already
      let D : Set W := {v}
      let U := ↥(Dᶜ)
      let H := F.induce Dᶜ
      have order : Fintype.card U+1=n := by
        have h : Nat.card U+1=Nat.card W := by
          simpa only [←Nat.card_eq_fintype_card,D,Set.ncard_singleton] using
            ActualCoreComponents.complement_order D
        simpa only [Nat.card_eq_fintype_card,size] using h
      have fall : Fintype.card U<n := by omega
      have removed : H.edgeFinset.card+F.degree v=F.edgeFinset.card := by
        change (F.induce ({v}ᶜ : Set W)).edgeFinset.card+F.degree v=F.edgeFinset.card
        rw [card_edgeFinset_induce_compl_singleton,card_edgeFinset_deleteIncidenceSet]
        exact Nat.sub_add_cancel (F.degree_le_card_edgeFinset v)
      have same : degree F.Adj v=F.degree v := by
        calc
          _ = Nat.card {u : W // F.Adj v u} := by simp only [TwoPathExtension.degree,←Nat.card_eq_fintype_card]
          _ = _ := by rw [←card_neighborSet_eq_degree,←Nat.card_eq_fintype_card];rfl
      rw [same] at low
      have shift : (n+2)^2=(n+1)^2+2*n+3 := by ring
      rw [shift] at dense
      have smallerDense : (Fintype.card U+2)^2+length^2<4*H.edgeFinset.card := by
        rw [show Fintype.card U+2=n+1 by omega]
        omega
      obtain ⟨core⟩ := smaller _ fall U rfl H smallerDense
      let embed : core.carrier ↪ W :=
        core.embed.trans ⟨Subtype.val,Subtype.val_injective⟩
      exact ⟨⟨core.carrier,core.finite,embed,core.room,core.minimum⟩⟩
  exact prove (Fintype.card V) V rfl G dense

#check recruit
#print axioms recruit

end Erdos556External.DensePrescribedEndsCore
