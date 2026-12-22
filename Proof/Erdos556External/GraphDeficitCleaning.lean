module
import all Erdos556External.SelectedDegreeBudget
import all Erdos556External.ActualCoreComponents

/-! Christian Hissibini, private. The deficit budget controls how many
vertices can have a large missing degree. The cleaned graph is the
induced graph of all remaining vertices. -/
namespace Erdos556External.GraphDeficitCleaning

open SimpleGraph RamseyC9
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def limit (n r : Nat) : Nat := (n-r-4)/2

structure Clean {V : Type u} [Fintype V] (G : SimpleGraph V) (r : Nat) where
  removed : Set V
  few : removed.ncard≤r
  minimum : ∀ v : ↥(removedᶜ),Fintype.card ↥(removedᶜ)+2≤
    2*TwoPathExtension.degree (G.induce removedᶜ).Adj v

theorem recruit {V : Type u} [Fintype V] (G : SimpleGraph V) (r : Nat)
    (room : r+5≤Fintype.card V)
    (budget : Gᶜ.edgeFinset.card+Nat.choose (r+1) 2<(r+1)*(limit (Fintype.card V) r+1)) :
    Nonempty (Clean G r) := by
  classical
  let n := Fintype.card V
  let K := Gᶜ
  let d := limit n r
  let D : Set V := {v | d<K.degree v}
  have few : D.ncard≤r := by
    by_contra! tooMany
    letI : Fintype D := Fintype.ofFinite D
    have card : Fintype.card D=D.ncard := Set.fintypeCard_eq_ncard D
    obtain ⟨selected⟩ : Nonempty (Fin (r+1) ↪ D) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,card];omega)
    let label (i : Fin (r+1)) : Fin n := Fintype.equivFin V (selected i).val
    have injective : Function.Injective label :=
      fun _ _ same=>selected.injective (Subtype.ext ((Fintype.equivFin V).injective same))
    let xs := List.ofFn label
    let whole := List.finRange n
    let H := ActualOddBase.labelled K
    have exactDegree (i : Fin (r+1)) : d+1≤H.degreeIn whole (label i) := by
      have large : d<K.degree (selected i).val := (selected i).property
      change d+1≤(ActualOddBase.labelled K).degreeIn (List.finRange n) (Fintype.equivFin V (selected i).val)
      rw [ActualOddBase.labelled_degree,Equiv.symm_apply_apply]
      have eq : TwoPathExtension.degree K.Adj (selected i).val=K.degree (selected i).val := by
        calc
          _ = Nat.card {w : V // K.Adj (selected i).val w} := by
            simp only [TwoPathExtension.degree,←Nat.card_eq_fintype_card]
          _ = _ := by
            rw [←K.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]
            rfl
      rw [eq]
      omega
    have lower : (r+1)*(d+1)≤(xs.map (H.degreeIn whole)).sum := by
      have counted := Finset.sum_le_sum
        (fun i (_ : i∈(Finset.univ : Finset (Fin (r+1))))=>exactDegree i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at counted
      let f := H.degreeIn whole ∘ label
      have enumeration : (List.finRange (r+1)).map f=List.ofFn f := by
        apply List.ext_getElem
        · simp
        · intro i hi hj
          simp only [List.getElem_map,List.getElem_finRange,List.getElem_ofFn]
          exact congrArg f (Fin.ext rfl)
      have amount : (∑ i : Fin (r+1),f i)=(List.ofFn f).sum := by
        rw [←enumeration,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
      simpa only [xs,List.map_ofFn,←amount,f,Function.comp_apply] using counted
    have upper := SelectedDegreeBudget.list_rows H whole xs (List.nodup_finRange n)
      (List.nodup_ofFn.mpr injective) (fun _ _=>List.mem_finRange _)
    rw [show xs.length=r+1 by simp [xs],show whole=List.finRange n by rfl,
      H.edgeCountIn_finRange,SelectedDegreeBudget.labelled_edges K] at upper
    change K.edgeFinset.card+Nat.choose (r+1) 2<(r+1)*(d+1) at budget
    simp only [←Set.ncard_coe_finset,coe_edgeFinset] at upper budget
    have sameSum : (xs.map (H.degreeIn (List.finRange n))).sum=(xs.map (H.degreeIn whole)).sum := rfl
    rw [sameSum] at upper
    omega
  refine ⟨⟨D,few,?_⟩⟩
  let H := G.induce Dᶜ
  have order := ActualCoreComponents.complement_order D
  intro v
  have limited : K.degree v.val≤d := by
    have old := v.property
    change ¬d<K.degree v.val at old
    omega
  have deficit : Hᶜ.degree v≤K.degree v.val := by
    let take (w : Hᶜ.neighborSet v) : K.neighborSet v.val :=
      ⟨w.val.val,(G.compl_adj _ _).mpr ⟨fun same=>
        ((H.compl_adj _ _).mp w.property).1 (Subtype.ext same),
        ((H.compl_adj _ _).mp w.property).2⟩⟩
    have injective : Function.Injective take := fun _ _ same=>
      Subtype.ext (Subtype.ext (congrArg (fun z : K.neighborSet v.val => z.val) same))
    have compare := Fintype.card_le_of_injective take injective
    simpa only [card_neighborSet_eq_degree] using compare
  have complement := H.degree_compl v
  have small := H.degree_lt_card_verts v
  have exactOrder : Nat.card ↥(Dᶜ)+D.ncard=Nat.card V := by
    simpa only [←Nat.card_eq_fintype_card] using order
  have count : Hᶜ.degree v=Nat.card ↥(Dᶜ)-1-H.degree v := by
    simpa only [←Nat.card_eq_fintype_card] using complement
  have top : H.degree v<Nat.card ↥(Dᶜ) := by
    simpa only [←Nat.card_eq_fintype_card] using small
  have rows : Nat.card {w : ↥(Dᶜ) // (G.induce Dᶜ).Adj v w}=H.degree v := by
    rw [←H.card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]
    rfl
  rw [Nat.card_eq_fintype_card (α := V)] at exactOrder
  have twice : Nat.card ↥(Dᶜ)+2≤2*H.degree v := by
    dsimp only [d,limit,n] at limited
    omega
  simpa only [TwoPathExtension.degree,←Nat.card_eq_fintype_card,rows] using twice

#print axioms recruit

end Erdos556External.GraphDeficitCleaning
