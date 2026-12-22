module
import all Erdos556External.RoutePathTransport
import all Erdos556External.TwoPathExtension

namespace Erdos556External.C28CutTripleJoin
open SimpleGraph Erdos556.OddWindows TwoPathExtension
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem joined {V : Type u} [Fintype V] (G : SimpleGraph V) (A S B : Finset V)
    (sSize : S.card=16) (bLo : 16≤B.card) (bHi : B.card<96)
    (disjointSB : Disjoint S B) (cover : ∀ x : V,x∈A ∨ x∈S ∨ x∈B)
    (separate : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (connected : ∀ D : Set V,D.ncard<16 → (G.induce Dᶜ).Connected)
    (minimum : ∀ b : ↥B,6≤degree (G.induce (B : Set V)).Adj b) :
    ∃ a∈S,∃ b∈S,a≠b ∧ ∃ x∈B,∃ z∈B,∃ y∈B,
      x≠z ∧ x≠y ∧ z≠y ∧ G.Adj a x ∧ G.Adj x z ∧ G.Adj z y ∧ G.Adj y b := by
  classical
  obtain ⟨a,b,onceA,onceB,length,paths,valid,_⟩ :=
    RoutePathTransport.recruit_indexed G 16 connected S B (by rw [sSize]) bLo
  have attached (i : Fin 16) : G.Adj (a i) (b i) := by
    obtain ⟨inS,inB,first,last,onlyS,onlyB⟩ := valid i
    have different : a i≠b i := fun equal=>
      Finset.disjoint_left.mp disjointSB inS (equal.symm ▸ inB)
    have nonzero : length i≠0 := by
      intro zero
      have same : (⟨0,by omega⟩ : Fin (length i+1))=⟨length i,by omega⟩ :=
        Fin.ext zero.symm
      exact different (first.symm.trans ((congrArg (paths i).vertex same).trans last))
    let k : Fin (length i) := ⟨length i-1,by omega⟩
    have atEnd : k.succ=(⟨length i,by omega⟩ : Fin (length i+1)) := by
      apply Fin.ext
      change length i-1+1=length i
      omega
    have edge := (paths i).step k
    change G.Adj ((paths i).vertex k.castSucc) ((paths i).vertex k.succ) at edge
    rw [atEnd,last] at edge
    let penultimate := (paths i).vertex k.castSucc
    have notB : penultimate∉B := by
      intro mem
      have same := (paths i).injective ((onlyB k.castSucc mem).trans last.symm)
      have vals := congrArg Fin.val same
      change length i-1=length i at vals
      omega
    have notA : penultimate∉A := fun mem=>separate _ mem _ inB edge
    exact onlyS k.castSucc ((cover penultimate).resolve_left notA |>.resolve_right notB) ▸ edge
  let H := G.induce (B : Set V)
  let ends (i : Fin 16) : ↥B := ⟨b i,(valid i).2.1⟩
  have touch : ∃ i j : Fin 16,i≠j ∧ ∃ z : ↥B,H.Adj (ends i) z ∧ H.Adj (ends j) z := by
    by_contra! no
    let N (i : Fin 16) := {z : ↥B // H.Adj (ends i) z}
    let f : (Σ i : Fin 16,N i) → ↥B := fun z=>z.2.val
    have injective : Function.Injective f := by
      rintro ⟨i,z⟩ ⟨j,w⟩ eq
      have same : z.val=w.val := eq
      have index : i=j := by
        by_contra different
        exact no i j different z.val z.property (same.symm ▸ w.property)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext same)
    have volume := Fintype.card_le_of_injective f injective
    rw [Fintype.card_sigma,Fintype.card_coe] at volume
    have low (i : Fin 16) : 6≤Fintype.card (N i) := minimum (ends i)
    have weight := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 16))) (fun i _=>low i)
    simp only [Finset.sum_const_nat (fun _ _=>rfl),Finset.card_univ,Fintype.card_fin] at weight
    omega
  obtain ⟨i,j,diff,z,ez,fz⟩ := touch
  refine ⟨a i,(valid i).1,a j,(valid j).1,fun e=>diff (onceA e),
    b i,(valid i).2.1,z.val,z.property,b j,(valid j).2.1,?_,?_,?_,attached i,ez,fz.symm,(attached j).symm⟩
  · exact G.ne_of_adj (show G.Adj (b i) z.val from ez)
  · exact fun e=>diff (onceB e)
  exact G.ne_of_adj (show G.Adj z.val (b j) from fz.symm)

#print axioms joined
end Erdos556External.C28CutTripleJoin
