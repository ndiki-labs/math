module
import all Erdos556External.ShortAvoidingRoutes

/-! Private #556, Christian Hissibini.
r85's bounded core: for each pair of seed vertices, three levels of real
short routes provide at most14 internal vertices and survive any two
deletions outside the pair. The first hit selects an avoiding route; a
second hit exhausts the two-element deletion budget.
-/
namespace Erdos556External.PairConnector

open SimpleGraph ShortAvoidingRoutes
open scoped Classical BigOperators
universe u

def SurvivesTwo {V : Type u} (G : SimpleGraph V) (a b : V) (internal : Finset V) : Prop :=
  ∀ S : Finset V, S.card ≤ 2 → a ∉ S → b ∉ S →
    ∃ p : G.Walk a b, p.IsPath ∧
      (∀ x ∈ p.support, x=a ∨ x=b ∨ x ∈ internal) ∧
      ∀ x ∈ p.support, x ∉ S

theorem cover_of_interior_subset {V : Type u} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (R : Finset V) (subset : interior p ⊆ R) :
    ∀ x ∈ p.support, x=a ∨ x=b ∨ x ∈ R := by
  intro x hx
  by_cases first : x=a
  · exact Or.inl first
  by_cases last : x=b
  · exact Or.inr (Or.inl last)
  exact Or.inr (Or.inr (subset ((mem_interior p).mpr ⟨hx,first,last⟩)))

theorem free_or_hit {V : Type u} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (S : Finset V) (aFree : a ∉ S) (bFree : b ∉ S) :
    (∀ x ∈ p.support, x ∉ S) ∨ ∃ x ∈ interior p, x ∈ S := by
  classical
  by_cases clean : ∀ x ∈ p.support, x ∉ S
  · exact Or.inl clean
  · push Not at clean
    obtain ⟨x,hx,hit⟩ := clean
    exact Or.inr ⟨x,(mem_interior p).mpr
      ⟨hx,fun h => aFree (h ▸ hit),fun h => bFree (h ▸ hit)⟩,hit⟩

theorem exists_connector {V : Type u} [Finite V] (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2)
    (deletion : ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected)
    (a b : V) (different : a ≠ b) :
    ∃ R : Finset V, R.card ≤ 14 ∧ SurvivesTwo G a b R := by
  classical
  let first := route G independenceTwo deletion ∅ (by simp) a b (by simp) (by simp)
  let I := interior first.walk
  let next : (x : {x : V // x ∈ I}) → Route G a b {x.val} := fun x =>
    route G independenceTwo deletion {x.val} (by simp) a b
      (by simpa only [Finset.mem_singleton] using ((mem_interior first.walk).mp x.property).2.1.symm)
      (by simpa only [Finset.mem_singleton] using ((mem_interior first.walk).mp x.property).2.2.symm)
  let J := fun x : {x : V // x ∈ I} => interior (next x).walk
  let last : (x : {x : V // x ∈ I}) → (y : {y : V // y ∈ J x}) → Route G a b {x.val,y.val} :=
    fun x y => route G independenceTwo deletion {x.val,y.val}
      (by by_cases h : x.val=y.val <;> simp [h]) a b
      (by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨((mem_interior first.walk).mp x.property).2.1.symm,
          ((mem_interior (next x).walk).mp y.property).2.1.symm⟩)
      (by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨((mem_interior first.walk).mp x.property).2.2.symm,
          ((mem_interior (next x).walk).mp y.property).2.2.symm⟩)
  let tail := fun x : {x : V // x ∈ I} =>
    J x ∪ (J x).attach.biUnion (fun y => interior (last x y).walk)
  let R := I ∪ I.attach.biUnion tail
  have firstFew : I.card ≤ 2 := interior_le_two first different
  have nextFew : ∀ x, (J x).card ≤ 2 := fun x => interior_le_two (next x) different
  have lastFew : ∀ x y, (interior (last x y).walk).card ≤ 2 := fun x y => interior_le_two (last x y) different
  have tailFew : ∀ x, (tail x).card ≤ 6 := by
    intro x
    have unionCount := Finset.card_biUnion_le (s := (J x).attach)
      (t := fun y => interior (last x y).walk)
    have sumCount : (∑ y ∈ (J x).attach, (interior (last x y).walk).card) ≤
        (J x).card*2 := by
      calc
        _ ≤ ∑ y ∈ (J x).attach, 2 := Finset.sum_le_sum (fun y _ => lastFew x y)
        _ = (J x).card*2 := by simp
    have count := Finset.card_union_le (J x) ((J x).attach.biUnion (fun y => interior (last x y).walk))
    have bound := nextFew x
    change (J x ∪ (J x).attach.biUnion (fun y => interior (last x y).walk)).card ≤ 6
    omega
  have totalFew : R.card ≤ 14 := by
    have unionCount := Finset.card_biUnion_le (s := I.attach) (t := tail)
    have sumCount : (∑ x ∈ I.attach, (tail x).card) ≤ I.card*6 := by
      calc
        _ ≤ ∑ x ∈ I.attach, 6 := Finset.sum_le_sum (fun x _ => tailFew x)
        _ = I.card*6 := by simp
    have count := Finset.card_union_le I (I.attach.biUnion tail)
    change (I ∪ I.attach.biUnion tail).card ≤ 14
    omega
  have firstIn : I ⊆ R := Finset.subset_union_left
  have tailIn : ∀ x : {x : V // x ∈ I}, tail x ⊆ R := by
    intro x z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,Finset.mem_attach _ _,hz⟩)
  have nextIn : ∀ x : {x : V // x ∈ I}, J x ⊆ R :=
    fun x => Finset.subset_union_left.trans (tailIn x)
  have lastIn : ∀ (x : {x : V // x ∈ I}) (y : {y : V // y ∈ J x}), interior (last x y).walk ⊆ R := by
    intro x y z hz
    apply tailIn x
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,Finset.mem_attach _ _,hz⟩)
  refine ⟨R,totalFew,?_⟩
  intro S few aFree bFree
  rcases free_or_hit first.walk S aFree bFree with clean | ⟨x,hx,hitX⟩
  · exact ⟨first.walk,first.path,cover_of_interior_subset _ R firstIn,clean⟩
  · let xx : {x : V // x ∈ I} := ⟨x,hx⟩
    rcases free_or_hit (next xx).walk S aFree bFree with clean | ⟨y,hy,hitY⟩
    · exact ⟨(next xx).walk,(next xx).path,cover_of_interior_subset _ R (nextIn xx),clean⟩
    · let yy : {y : V // y ∈ J xx} := ⟨y,hy⟩
      have ySupport := ((mem_interior (next xx).walk).mp hy).1
      have distinctHits : x ≠ y := by
        intro equal
        have noX := (next xx).clean y ySupport
        exact noX (by simp [xx,← equal])
      have pairSubset : ({x,y} : Finset V) ⊆ S := by simp [Finset.insert_subset_iff,hitX,hitY]
      have equal : S={x,y} := by
        have bound : S.card ≤ ({x,y} : Finset V).card := by
          simpa only [Finset.card_pair distinctHits] using few
        exact (Finset.eq_of_subset_of_card_le pairSubset bound).symm
      refine ⟨(last xx yy).walk,(last xx yy).path,cover_of_interior_subset _ R (lastIn xx yy),?_⟩
      intro z hz
      simpa only [equal] using (last xx yy).clean z hz

#check exists_connector
#print axioms exists_connector

theorem exists_connector_allow_equal {V : Type u} [Finite V] (G : SimpleGraph V)
    (independenceTwo : ∀ S : Set V, G.IsIndepSet S → S.ncard ≤ 2)
    (deletion : ∀ S : Set V, S.ncard < 3 → (G.induce Sᶜ).Connected) (a b : V) :
    ∃ R : Finset V, R.card ≤ 14 ∧ SurvivesTwo G a b R := by
  classical
  by_cases equal : a=b
  · subst b
    refine ⟨∅,by simp,?_⟩
    intro S _ aFree _
    refine ⟨Walk.nil,Walk.IsPath.nil,?_,?_⟩
    · intro x hx
      exact Or.inl (Walk.mem_support_nil_iff.mp hx)
    · intro x hx
      exact (Walk.mem_support_nil_iff.mp hx) ▸ aFree
  · exact exists_connector G independenceTwo deletion a b equal

end Erdos556External.PairConnector
