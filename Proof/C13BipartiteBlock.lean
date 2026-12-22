module
import all Erdos556External.ExteriorBlockReduction
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-! Christian Hissibini, private. A true bipartition of the induced
block and a stable-set bound on the full colour have the stated
consequences. The one-attachment condition uses an actual exterior
vertex of that same block. -/
namespace Erdos556External.C13BipartiteBlock

open RamseyC9
set_option autoImplicit false

def StableCap {n : Nat} (G : Graph n) (a : Nat) : Prop :=
  ∀ S : Finset (Fin n),(∀ u∈S,∀ v∈S,¬G.Adj u v) → S.card ≤ a

private def side {b : Nat} (part : Fin b→Bool) (c : Bool) : Finset (Fin b) :=
  Finset.univ.filter (fun i=>part i=c)

private theorem side_total {b : Nat} (part : Fin b→Bool) :
    (side part false).card+(side part true).card=b := by
  have disjoint : Disjoint (side part false) (side part true) := by
    apply Finset.disjoint_left.mpr
    intro i left right
    have leftValue : part i=false := (Finset.mem_filter.mp left).2
    have rightValue : part i=true := (Finset.mem_filter.mp right).2
    cases leftValue.symm.trans rightValue
  have cover : side part false ∪ side part true=Finset.univ := by
    ext i
    cases hp : part i <;> simp [side,hp]
  have card := Finset.card_union_of_disjoint disjoint
  rw [cover,Finset.card_univ,Fintype.card_fin] at card
  exact card.symm

private theorem side_stable {n b : Nat} (G : Graph n) (label : Fin b ↪ Fin n)
    (part : Fin b→Bool) (proper : ∀ i j,G.Adj (label i) (label j) → part i≠part j)
    (c : Bool) : ∀ u∈(side part c).map label,∀ v∈(side part c).map label,¬G.Adj u v := by
  intro u hu v hv edge
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
  exact proper i j edge ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

theorem bipartite_order_le {n b a : Nat} (G : Graph n) (label : Fin b ↪ Fin n)
    (stable : StableCap G a) (bipartite : (G.induced label).Bipartite) : b≤2*a := by
  obtain ⟨part,proper⟩ := bipartite
  have cut c := stable ((side part c).map label) (side_stable G label part proper c)
  have low := cut false
  have high := cut true
  rw [Finset.card_map] at low high
  have total := side_total part
  omega

theorem bipartite_order_lt {n b a : Nat} (G : Graph n) (label : Fin b ↪ Fin n)
    (stable : StableCap G a) (bipartite : (G.induced label).Bipartite)
    (x : Fin n) (outside : ∀ i,label i≠x)
    (one : ∀ i j,G.Adj x (label i) → G.Adj x (label j) → i=j) : b<2*a := by
  classical
  obtain ⟨part,proper⟩ := bipartite
  have safe : ∃ c : Bool,∀ i∈side part c,¬G.Adj x (label i) := by
    by_cases meets : ∃ i∈side part false,G.Adj x (label i)
    · obtain ⟨i,inFalse,edge⟩ := meets
      refine ⟨true,?_⟩
      intro j inTrue second
      have same := one i j edge second
      subst j
      have impossible := ((Finset.mem_filter.mp inFalse).2).symm.trans (Finset.mem_filter.mp inTrue).2
      cases impossible
    exact ⟨false,fun i mem edge=>meets ⟨i,mem,edge⟩⟩
  obtain ⟨c,clean⟩ := safe
  let S := (side part c).map label
  have new : x∉S := by
    intro member
    obtain ⟨i,_,same⟩ := Finset.mem_map.mp member
    exact outside i same
  have larger : ∀ u∈insert x S,∀ v∈insert x S,¬G.Adj u v := by
    intro u hu v hv edge
    rcases Finset.mem_insert.mp hu with sameU | remainingU
    · rw [sameU] at edge
      rcases Finset.mem_insert.mp hv with sameV | remainingV
      · rw [sameV] at edge
        exact G.loopless x edge
      obtain ⟨i,inSide,same⟩ := Finset.mem_map.mp remainingV
      rw [←same] at edge
      exact clean i inSide edge
    rcases Finset.mem_insert.mp hv with sameV | remainingV
    · rw [sameV] at edge
      obtain ⟨i,inSide,same⟩ := Finset.mem_map.mp remainingU
      rw [←same] at edge
      exact clean i inSide (G.symmetric edge)
    exact side_stable G label part proper c u remainingU v remainingV edge
  have extended := stable (insert x S) larger
  rw [Finset.card_insert_of_notMem new,Finset.card_map] at extended
  have cut d := stable ((side part d).map label) (side_stable G label part proper d)
  have total := side_total part
  cases c
  · have opposite := cut true
    rw [Finset.card_map] at opposite
    omega
  · have opposite := cut false
    rw [Finset.card_map] at opposite
    omega

#print axioms bipartite_order_le
#print axioms bipartite_order_lt

end Erdos556External.C13BipartiteBlock
