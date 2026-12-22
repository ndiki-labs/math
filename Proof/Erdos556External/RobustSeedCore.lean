module
import all Erdos556External.PairConnector

/-! Private #556, Christian Hissibini.
Construct a robust core from the <=6 seed and <=14 internal vertices per
unordered seed pair. An auxiliary finite ordering selects each pair once,
giving r85's bound216. Every
superset induces a connected graph after any two deletions. The proof is
structural and does not enumerate graphs.
-/
namespace Erdos556External.RobustSeedCore

open SimpleGraph PairConnector
open scoped Classical BigOperators
universe u

theorem free_of_three {V : Type u} (S : Finset V) (few : S.card ≤ 2)
    (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    a ∉ S ∨ b ∉ S ∨ c ∉ S := by
  classical
  by_contra absent
  push Not at absent
  have subset : ({a,b,c} : Finset V) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨absent.1,absent.2.1,absent.2.2⟩
  have count := Finset.card_le_card subset
  have three : ({a,b,c} : Finset V).card=3 := by simp [ab,ac,bc]
  omega

theorem exists_robust_core {V : Type u} [Finite V] (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2)
    (deletion : ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected) :
    ∃ C : Finset V, C.card ≤ 216 ∧
      ∀ E : Finset V, C ⊆ E → ∀ S : Finset V, S.card ≤ 2 →
        (G.induce {v | v ∈ E ∧ v ∉ S}).Connected := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨seed,seedFew,dominating⟩ := SmallDominatingCore.exists_threeDominating_six G independenceTwo
  let D := seed.toFinite.toFinset
  have dFew : D.card ≤ 6 := by rwa [Set.ncard_eq_toFinset_card seed] at seedFew
  have dominates : ∀ x : V, x ∉ D → ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c := by
    simpa only [D,Set.Finite.mem_toFinset] using dominating
  have dMany : 3 ≤ D.card := by
    by_contra small
    have few : D.card ≤ 2 := by omega
    have connected := deletion (D : Set V) (by simpa using (show D.card < 3 by omega))
    obtain ⟨x⟩ := connected.nonempty
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,_,_,_⟩ := dominates x.val x.property
    have free := free_of_three D few a b c ab ac bc
    exact free.elim (fun h => h ha) (fun h => h.elim (fun h => h hb) (fun h => h hc))
  choose R bound survives using (fun p : V×V =>
    exists_connector_allow_equal G independenceTwo deletion p.1 p.2)
  let pairs := (D.product D).filter (fun p => p.1 < p.2)
  let C := D ∪ pairs.biUnion R
  have pairCount : pairs.card ≤ 15 := by
    have count : pairs.card=D.card.choose 2 := Finset.card_product_filter_lt
    rw [count]
    have checked : ∀ n : Fin 7, n.val.choose 2 ≤ 15 := by decide
    exact checked ⟨D.card,by omega⟩
  have coreFew : C.card ≤ 216 := by
    have sumBound : (∑ p ∈ pairs, (R p).card) ≤ pairs.card*14 := by
      calc
        _ ≤ ∑ p ∈ pairs,14 := Finset.sum_le_sum (fun p _ => bound p)
        _ = pairs.card*14 := by simp
    have unionBound := Finset.card_biUnion_le (s := pairs) (t := R)
    have count := Finset.card_union_le D (pairs.biUnion R)
    have productBound := Nat.mul_le_mul_right 14 pairCount
    change (D ∪ pairs.biUnion R).card ≤ 216
    omega
  have seedInCore : D ⊆ C := Finset.subset_union_left
  have pairInCore : ∀ a ∈ D, ∀ b ∈ D, a < b → R (a,b) ⊆ C := by
    intro a ha b hb ordered z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ordered⟩,hz⟩)
  refine ⟨C,coreFew,?_⟩
  intro E contains S few
  let U : Set V := {v | v ∈ E ∧ v ∉ S}
  let H := G.induce U
  have seedIn : D ⊆ E := seedInCore.trans contains
  have survivingSeed : ∃ d ∈ D, d ∉ S := by
    by_contra absent
    push Not at absent
    have subset : D ⊆ S := absent
    have count := Finset.card_le_card subset
    omega
  obtain ⟨d,hd,dFree⟩ := survivingSeed
  have nonempty : Nonempty U := ⟨⟨d,seedIn hd,dFree⟩⟩
  have ascendingConnected : ∀ a (ha : a ∈ D) (aFree : a ∉ S),
      ∀ b (hb : b ∈ D) (bFree : b ∉ S),
      a < b → H.Reachable ⟨a,seedIn ha,aFree⟩ ⟨b,seedIn hb,bFree⟩ := by
    intro a ha aFree b hb bFree ordered
    obtain ⟨p,path,covered,clean⟩ := survives (a,b) S few aFree bFree
    have inside : ∀ x ∈ p.support, x ∈ U := by
      intro x hx
      refine ⟨?_,clean x hx⟩
      rcases covered x hx with rfl | rfl | internal
      · exact seedIn ha
      · exact seedIn hb
      · exact contains (pairInCore a ha b hb ordered internal)
    exact ⟨p.induce U inside⟩
  have pairConnected : ∀ a (ha : a ∈ D) (aFree : a ∉ S),
      ∀ b (hb : b ∈ D) (bFree : b ∉ S),
      H.Reachable ⟨a,seedIn ha,aFree⟩ ⟨b,seedIn hb,bFree⟩ := by
    intro a ha aFree b hb bFree
    rcases lt_trichotomy a b with ordered | rfl | reverse
    · exact ascendingConnected a ha aFree b hb bFree ordered
    · exact Reachable.rfl
    · exact (ascendingConnected b hb bFree a ha aFree reverse).symm
  have attached : ∀ x : U, ∃ (a : V) (ha : a ∈ D) (aFree : a ∉ S),
      H.Reachable x ⟨a,seedIn ha,aFree⟩ := by
    intro x
    by_cases member : x.val ∈ D
    · exact ⟨x.val,member,x.property.2,Reachable.refl x⟩
    · obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,xa,xb,xc⟩ := dominates x.val member
      rcases free_of_three S few a b c ab ac bc with aFree | bFree | cFree
      · exact ⟨a,ha,aFree,Adj.reachable (show H.Adj x ⟨a,seedIn ha,aFree⟩ from xa)⟩
      · exact ⟨b,hb,bFree,Adj.reachable (show H.Adj x ⟨b,seedIn hb,bFree⟩ from xb)⟩
      · exact ⟨c,hc,cFree,Adj.reachable (show H.Adj x ⟨c,seedIn hc,cFree⟩ from xc)⟩
  refine {preconnected := ?_,nonempty := nonempty}
  intro x y
  obtain ⟨a,ha,aFree,xa⟩ := attached x
  obtain ⟨b,hb,bFree,yb⟩ := attached y
  exact xa.trans ((pairConnected a ha aFree b hb bFree).trans yb.symm)

#check exists_robust_core
#print axioms exists_robust_core

end Erdos556External.RobustSeedCore
