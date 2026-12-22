module
public meta import Lean.PrivateName
import all Erdos556External.HamiltonConnectedOre
import Lean

/-! Christian Hissibini, private. One locally admissible missing edge
can be removed from a Hamilton order with prescribed endpoints. A
completion argument only needs one admissible edge at each stage. -/
namespace Erdos556External.HamiltonConnectedClosure

open SimpleGraph HamiltonConnectedOre
open scoped Classical
set_option autoImplicit false
set_option warningAsError true
universe u

macro "closureOreFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.HamiltonConnectedOre name.getId))

private theorem pull {V : Type u} [Fintype V] (J : SimpleGraph V) {u v x y : V}
    (unequal : u≠v) (size : 2≤Fintype.card V)
    (sum : Fintype.card V+1≤J.degree u+J.degree v)
    (path : HamiltonOrder ((closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) J unequal)
      x y size) : Nonempty (HamiltonOrder J x y size) := by
  classical
  let f := path.vertex
  by_cases already : ∀ i : Nat,∀ hi : i+1<Fintype.card V,
      J.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)
  · exact ⟨⟨f,path.starts,path.ends,already⟩⟩
  push Not at already
  obtain ⟨gap,gapRoom,absent⟩ := already
  have added (j : Nat) (hj : j+1<Fintype.card V)
      (no : ¬J.Adj (f ⟨j,by omega⟩) (f ⟨j+1,hj⟩)) :
      (f ⟨j,by omega⟩=u ∧ f ⟨j+1,hj⟩=v) ∨
        (f ⟨j,by omega⟩=v ∧ f ⟨j+1,hj⟩=u) := by
    have native := path.edge j hj
    change J.Adj (f ⟨j,by omega⟩) (f ⟨j+1,hj⟩) ∨ _ at native
    exact native.resolve_left no
  have unique (i : Nat) (hi : i+1<Fintype.card V) (also : ¬J.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)) :
      i=gap := by
    rcases added i hi also with straight | reverse <;>
      rcases added gap gapRoom absent with gapStraight | gapReverse
    · exact congrArg Fin.val (f.injective (straight.1.trans gapStraight.1.symm))
    · have eq1 := congrArg Fin.val (f.injective (straight.1.trans gapReverse.2.symm))
      have eq2 := congrArg Fin.val (f.injective (straight.2.trans gapReverse.1.symm))
      change i=gap+1 at eq1
      change i+1=gap at eq2
      omega
    · have eq1 := congrArg Fin.val (f.injective (reverse.1.trans gapStraight.2.symm))
      have eq2 := congrArg Fin.val (f.injective (reverse.2.trans gapStraight.1.symm))
      change i=gap+1 at eq1
      change i+1=gap at eq2
      omega
    · exact congrArg Fin.val (f.injective (reverse.1.trans gapReverse.1.symm))
  have good : ∀ i : Nat,∀ hi : i+1<Fintype.card V,i≠gap →
      J.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩) :=
    fun i hi unequal => not_not.mp (fun no => unequal (unique i hi no))
  have together : Fintype.card V+1≤J.degree (f ⟨gap,by omega⟩)+J.degree (f ⟨gap+1,gapRoom⟩) := by
    rcases added gap gapRoom absent with ⟨one,two⟩ | ⟨one,two⟩
    · rw [one,two]
      exact sum
    rw [one,two]
    omega
  obtain ⟨fixed,start,last,along⟩ := HamiltonPathGap.repair J f gapRoom together good
  exact ⟨⟨fixed,start.trans path.starts,last.trans path.ends,along⟩⟩

theorem prescribed {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : 2≤Fintype.card V) (x y : V) (different : x≠y)
    (choose_edge : ∀ H : SimpleGraph V,G≤H → (¬∀ u v : V,u≠v → H.Adj u v) →
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ Fintype.card V+1≤H.degree u+H.degree v) :
    Nonempty (HamiltonOrder G x y size) := by
  classical
  let capacity := (⊤ : SimpleGraph V).edgeFinset.card
  have descend : ∀ k,∀ H : SimpleGraph V,G≤H → capacity-H.edgeFinset.card=k →
      Nonempty (HamiltonOrder H x y size) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro H covered missingCount
      by_cases complete : ∀ u v : V,u≠v → H.Adj u v
      · exact (closureOreFact% Erdos556External.HamiltonConnectedOre.complete_order)
          H complete x y different size
      obtain ⟨u,v,unequal,missing,sum⟩ := choose_edge H covered complete
      let J := (closureOreFact% Erdos556External.HamiltonConnectedOre.addLink) H unequal
      have sub : H≤J := fun _ _ edge=>Or.inl edge
      have newEdge : J.Adj u v := Or.inr (Or.inl ⟨rfl,rfl⟩)
      have strictly : H<J := lt_of_le_not_ge sub (fun reverse=>missing (reverse newEdge))
      have grew := Finset.card_lt_card (edgeFinset_strict_mono strictly)
      have cap : J.edgeFinset.card≤capacity := Finset.card_le_card (edgeFinset_mono le_top)
      have smaller : capacity-J.edgeFinset.card<k := by omega
      obtain ⟨path⟩ := ih (capacity-J.edgeFinset.card) smaller J (covered.trans sub) rfl
      exact pull H unequal size sum path
  exact descend (capacity-G.edgeFinset.card) G (le_refl _) rfl

/-- Complete a large set of high-degree vertices, then its cross edges,
then the edges on the small complement. The common-neighbor conclusion
uses the original graph and only the high-degree vertices. -/
theorem from_good_vertices {V : Type u} [Fintype V] (G : SimpleGraph V)
    (good : Finset V) (size : 15≤Fintype.card V) (many : Fintype.card V≤good.card+7)
    (minDegree : ∀ x,11≤G.degree x)
    (high : ∀ x∈good,Fintype.card V+2≤2*G.degree x) :
    ∃ room : 2≤Fintype.card V,∀ a b,a≠b →
      Nonempty (HamiltonOrder G a b room) ∧
        (a∈good → b∈good → ∃ z,G.Adj a z ∧ G.Adj b z) := by
  classical
  have room : 2≤Fintype.card V := by omega
  have admissible (H : SimpleGraph V) (inside : G≤H)
      (someMissing : ¬∀ u v : V,u≠v → H.Adj u v) :
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ Fintype.card V+1≤H.degree u+H.degree v := by
    have minH (x : V) : 11≤H.degree x := (minDegree x).trans (G.degree_le_of_le inside)
    by_cases clique : ∀ x∈good,∀ y∈good,x≠y → H.Adj x y
    swap
    · push Not at clique
      obtain ⟨x,hx,y,hy,different,missing⟩ := clique
      have xle : G.degree x≤H.degree x := G.degree_le_of_le inside
      have yle : G.degree y≤H.degree y := G.degree_le_of_le inside
      have xa := Nat.mul_le_mul_left 2 xle
      have ya := Nat.mul_le_mul_left 2 yle
      have gx := high x hx
      have gy := high y hy
      exact ⟨x,y,different,missing,by omega⟩
    by_cases joined : ∀ x∈good,∀ y : V,y∉good → H.Adj x y
    swap
    · push Not at joined
      obtain ⟨x,hx,y,hy,noEdge⟩ := joined
      have broad : good.erase x ⊆ H.neighborFinset x := by
        intro z hz
        have mem := Finset.mem_erase.mp hz
        exact (H.mem_neighborFinset x z).mpr (clique x hx z mem.2 mem.1.symm)
      have count := Finset.card_le_card broad
      rw [Finset.card_erase_of_mem hx,card_neighborFinset_eq_degree] at count
      have floor := minH y
      exact ⟨x,y,fun same=>hy (same ▸ hx),noEdge,by omega⟩
    push Not at someMissing
    obtain ⟨x,y,different,absent⟩ := someMissing
    have outsideX : x∉good := by
      intro hx
      by_cases hy : y∈good
      · exact absent (clique x hx y hy different)
      exact absent (joined x hx y hy)
    have outsideY : y∉good := fun hy=>absent (joined y hy x outsideX).symm
    have stock {v : V} (out : v∉good) : good.card≤H.degree v := by
      rw [←card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun z hz=>(H.mem_neighborFinset v z).mpr (joined z hz v out).symm)
    have gx := stock outsideX
    have gy := stock outsideY
    exact ⟨x,y,different,absent,by omega⟩
  refine ⟨room,fun a b different=>⟨prescribed G room a b different admissible,?_⟩⟩
  intro ha hb
  have aa := high a ha
  have bb := high b hb
  have bound : Fintype.card V<G.degree a+G.degree b := by omega
  rw [←G.card_neighborFinset_eq_degree,←G.card_neighborFinset_eq_degree] at bound
  obtain ⟨z,hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (s := Finset.univ) (t := G.neighborFinset a) (u := G.neighborFinset b)
    (Finset.subset_univ _) (Finset.subset_univ _) (by rw [Finset.card_univ];exact bound)
  exact ⟨z,(G.mem_neighborFinset a z).mp (Finset.mem_inter.mp hz).1,
    (G.mem_neighborFinset b z).mp (Finset.mem_inter.mp hz).2⟩

#print axioms prescribed
#print axioms from_good_vertices

end Erdos556External.HamiltonConnectedClosure
