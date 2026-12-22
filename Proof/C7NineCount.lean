module
import all C7NineBasic
namespace Erdos556External.C7NineCount
open RamseyC9 ExteriorBlockReduction C7CoreSides C7CoreContacts C7OuterGift C7NoGift C7OuterLedger
open C7NineBasic
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 24000
open scoped Classical BigOperators
variable {G : Graph 25} {L R H K J : Set25}

theorem diffsize {D : Set25} (sub : K⊆H) (d : D=H\K) : D.card+K.card=H.card := by
  rw [d,Finset.card_sdiff_of_subset sub]
  have := Finset.card_le_card sub
  omega

theorem split (G : Graph 25) (sub : K⊆H) :
    edges G H=edges G (H\K)+edges G K +∑ x∈H\K,(contacts G K x).card := by
  have sep : Disjoint (H\K) K := Finset.disjoint_left.mpr (fun {_} h=> (Finset.mem_sdiff.mp h).2)
  have cost := join G sep
  rw [Finset.sdiff_union_of_subset sub] at cost
  exact cost

theorem lower {D : Set25} {k : Nat} (low : ∀ x∈D,k≤(contacts G K x).card) :
    D.card*k≤∑ x∈D,(contacts G K x).card := by
  have h := Finset.sum_le_sum (s:=D) low
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at h
  exact h

theorem atLeastTwo (free : ¬ContainsExact G 7) (h : H.card=7)
    (inc : K⊆H) (many : 4≤K.card) (k : Clique G K) (jsub : J⊆H)
    (covers : ∀ x∈H,x∈K ∨ x∈J) (j : 4≤J.card→Clique G J) :
    2≤(H\J).card := by
  by_contra! few
  have lim := cap (A:=H) free (by omega)
  rw [h,show price 7=16 by decide] at lim
  have cost := split G inc
  rw [C7NineBasic.count k] at cost
  have sz := diffsize inc rfl
  have sj := diffsize jsub rfl
  rw [h] at sz sj
  have clique := j (by omega)
  have other : H\K ⊆ J := by
    intro x hx
    obtain ⟨m,e⟩ := Finset.mem_sdiff.mp hx
    exact (covers _ m).resolve_left e
  have smaller : Clique G (H\K) := fun _ hx _ hy=>clique _ (other hx) _ (other hy)
  rw [C7NineBasic.count smaller] at cost
  have hit (x : Fin 25) (hx : x∈H\K) : K.card-1≤(contacts G K x).card := by
    have sub : K ⊆ contacts G K x ∪ (H\J) := by
      intro a ha
      by_cases ja : a∈J
      · have ne : x≠a := fun e=>(Finset.mem_sdiff.mp hx).2 (e.symm ▸ ha)
        exact Finset.mem_union_left _ (member.mpr ⟨ha,clique _ (other hx) _ ja ne⟩)
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨inc ha,ja⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  have bill := lower hit
  have numeric : ∀ a b : Fin 8,4≤a.val→b.val+a.val=7→
      16<b.val.choose 2+a.val.choose 2+b.val*(a.val-1) := by decide +kernel
  have strong := numeric ⟨K.card,by omega⟩ ⟨(H\K).card,by omega⟩ many sz
  simp only at strong
  omega

theorem pick (free : ¬ContainsExact G 7) (h : H.card=7)
    (inc : K⊆H) (many : 4≤K.card) (k : Clique G K) (jsub : J⊆H)
    (covers : ∀ x∈H,x∈K ∨ x∈J) (j : 4≤J.card→Clique G J)
    {r : Fin 25} (out : r∉H) (hit : ∀ x∈H\J,G.Adj r x) :
    K.card≤5 ∧ ∃ x∈H\K,2≤(K\contacts G K x).card := by
  have min := atLeastTwo free h inc many k jsub covers j
  have hcap := cap (A:=H) free (by omega)
  rw [h,show price 7=16 by decide] at hcap
  have cost := split G inc
  rw [C7NineBasic.count k] at cost
  have sz := diffsize inc rfl
  have sj := diffsize jsub rfl
  rw [h] at sz sj
  have up : K.card≤5 := by
    by_contra! n
    have miss : r∉K := fun e=>out (inc e)
    have sub : H\J⊆contacts G K r := by
      intro x hx
      obtain ⟨hh,nj⟩ := Finset.mem_sdiff.mp hx
      exact member.mpr ⟨(covers _ hh).resolve_right nj,hit x hx⟩
    have load := Finset.card_le_card sub
    have bound : (insert r K).card=K.card+1 := Finset.card_insert_of_notMem miss
    have cap' := cap (A:=insert r K) free (by omega)
    rw [C7NineBasic.add G miss,C7NineBasic.count k,bound] at cap'
    have numeric : ∀ a : Fin 8,6≤a.val→price (a.val+1)<a.val.choose 2+2 := by decide +kernel
    have strong := numeric ⟨K.card,by omega⟩ n
    simp only at strong
    omega
  refine ⟨up,?_⟩
  by_contra! miss
  have pay (x : Fin 25) (hx : x∈H\K) : K.card-1≤(contacts G K x).card := by
    have small := miss _ hx
    rw [Finset.card_sdiff_of_subset (show contacts G K x ⊆ K from Finset.filter_subset _ _)] at small
    omega
  have bill := lower pay
  have scale : 15≤K.card.choose 2+(H\K).card*(K.card-1) := by
    have numeric : ∀ a b : Fin 8,4≤a.val→a.val≤5→b.val+a.val=7→
      15≤a.val.choose 2+b.val*(a.val-1) := by decide +kernel
    exact numeric ⟨K.card,by omega⟩ ⟨(H\K).card,by omega⟩ many up sz
  have k4 : K.card=4 := by
    by_contra ne
    rw [show K.card=5 by omega,show (H\K).card=2 by omega,show Nat.choose 5 2=10 by decide] at scale
    rw [show K.card=5 by omega,show Nat.choose 5 2=10 by decide] at cost
    rw [show (H\K).card=2 by omega,show K.card=5 by omega] at bill
    omega
  by_cases enough : 4≤J.card
  · have other : H\K ⊆ J := by
      intro x hx
      obtain ⟨m,e⟩ := Finset.mem_sdiff.mp hx
      exact (covers _ m).resolve_left e
    have smaller : Clique G (H\K) := fun _ hx _ hy=>j enough _ (other hx) _ (other hy)
    have extra := C7NineBasic.count smaller
    rw [show (H\K).card=3 by omega,show Nat.choose 3 2=3 by decide] at extra
    omega
  have sub : H\J⊆contacts G H r := fun _ hx=>member.mpr ⟨(Finset.mem_sdiff.mp hx).1,hit _ hx⟩
  have load := Finset.card_le_card sub
  have size : (insert r H).card=8 := by rw [Finset.card_insert_of_notMem out,h]
  have cap' := cap (A:=insert r H) free (by omega)
  rw [C7NineBasic.add G out,size,show price 8=18 by decide] at cap'
  omega

#print axioms pick
end Erdos556External.C7NineCount
