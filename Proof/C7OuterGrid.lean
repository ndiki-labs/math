module
import all C7CoreSecond
namespace Erdos556External.C7OuterGrid
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond
open C7DenseBipartiteFivePaths (defects defect)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
open scoped Classical

variable {n : Nat} {G : Graph n} {A B : Finset (Fin n)}

def Grid (G : Graph n) (A B : Finset (Fin n)) : Prop :=
  ∀ a∈A,∀ c∈A,a≠c→∀ b∈B,∀ d∈B,b≠d→G.Adj a b ∨ G.Adj a d ∨ G.Adj c b ∨ G.Adj c d

theorem transpose (p : Grid G A B) : Grid G B A := by
  intro a ha c hc diff b hb d hd sep
  rcases p b hb d hd sep a ha c hc diff with h|h|h|h
  · exact Or.inl (G.symmetric h)
  · exact Or.inr (Or.inr (Or.inl (G.symmetric h)))
  · exact Or.inr (Or.inl (G.symmetric h))
  exact Or.inr (Or.inr (Or.inr (G.symmetric h)))

theorem count {x y z : Fin n} (s : Shore G A B) (hx : x∈A)
    (hy : y∈B) (hz : z∈B) (diff : y≠z) (a : ¬G.Adj x y) (b : ¬G.Adj x z) :
    cutoff n+2≤B.card := by
  have part : contacts G B x ∪ {y,z} ⊆ B := by
    intro w h
    rcases Finset.mem_union.mp h with h|h
    · exact (member.mp h).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have dis : Disjoint (contacts G B x) ({y,z} : Finset (Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro w e h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact a (member.mp e).2
    exact b (member.mp e).2
  have bound := Finset.card_le_card part
  have pair : ({y,z} : Finset (Fin n)).card=2 := by simp [diff]
  rw [Finset.card_union_of_disjoint dis,pair,degree_contacts s hx] at bound
  have := s.high x
  omega

theorem tiny (s : Shore G A B) (h : A.card≤7 ∨ B.card≤7) : Grid G A B := by
  intro a ha c hc ac b hb d hd bd
  by_contra! miss
  have la := count (C7CoreSides.flip s) hb ha hc ac (fun e=>miss.1 (G.symmetric e))
    (fun e=>miss.2.2.1 (G.symmetric e))
  have lb := count s ha hb hd bd miss.1 miss.2.1
  have tot := sizes s
  have low := s.size
  by_cases twelve : n=12
  · have part : (({a,c} : Finset (Fin n)) ×ˢ ({b,d} : Finset (Fin n))) ⊆ defects G A B := by
      rintro ⟨u,v⟩ p
      simp only [Finset.mem_product,Finset.mem_insert,Finset.mem_singleton] at p
      apply (defect G A B u v).mpr
      rcases p with ⟨rfl|rfl,rfl|rfl⟩
      · exact ⟨ha,hb,miss.1⟩
      · exact ⟨ha,hd,miss.2.1⟩
      · exact ⟨hc,hb,miss.2.2.1⟩
      exact ⟨hc,hd,miss.2.2.2⟩
    have total := Finset.card_le_card part
    rw [Finset.card_product,show ({a,c} : Finset (Fin n)).card=2 by simp [ac],
      show ({b,d} : Finset (Fin n)).card=2 by simp [bd]] at total
    have := (small_order s twelve).2.2
    have := (small_order (C7CoreSides.flip s) twelve).2.2
    have same := bill (C7CoreSides.flip s)
    have reverse := bill s
    rw [Nat.mul_comm] at same
    omega
  unfold cutoff at la lb
  split_ifs at la lb <;> omega

theorem mapped {m : Nat} (f : Fin m ↪ Fin n) {U V : Finset (Fin m)}
    (s : Shore (G.induced f) U V) (h : (U.map f).card≤7 ∨ (V.map f).card≤7) :
    Grid G (U.map f) (V.map f) := by
  rw [Finset.card_map,Finset.card_map] at h
  intro a ha c hc ac b hb d hd bd
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hc
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hd
  exact tiny s h _ hu _ hv (fun e=>ac (congrArg f e)) _ hw _ hz (fun e=>bd (congrArg f e))

#print axioms mapped
end Erdos556External.C7OuterGrid
