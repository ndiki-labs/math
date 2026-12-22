module
import all C13Bipartite39Exterior
import all C13DefectPacking

/-! Christian Hissibini, private. Two distinct anchors on the large
shore of the order-39 block have a short actual path. Separate row
and column debts are charged against the same bipartite cut. -/
namespace Erdos556External.C13Bipartite39ShortReturn

open RamseyC9 C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false

private theorem two_neighbors (G : Graph 39) (two : G.IsTwoConnected) (x : Fin 39) :
    ∃ u v,u≠v ∧ G.Adj x u ∧ G.Adj x v := by
  have stock : ∀ a b : Fin 39,∃ z : Fin 39,z≠a ∧ z≠b := by decide +kernel
  have next (r : Fin 39) (out : x≠r) : ∃ u,u≠r ∧ G.Adj x u := by
    obtain ⟨y,yx,yr⟩ := stock x r
    obtain ⟨k,P,free⟩ := two.2 r x y out yr
    have positive : 0<k := by
      by_contra! h
      have zero : k=0 := by omega
      subst k
      exact yx (P.last.symm.trans P.first)
    let j : Fin k := ⟨0,positive⟩
    have edge := P.consecutive j
    have start : P.vertex j.castSucc=x := P.first
    exact ⟨P.vertex j.succ,free _,Eq.mp (congrArg (fun t=>G.Adj t (P.vertex j.succ)) start) edge⟩
  obtain ⟨y,yx,_⟩ := stock x x
  obtain ⟨u,_,edge⟩ := next y yx.symm
  obtain ⟨v,vu,further⟩ := next u (fun eq=>G.loopless x (eq.symm ▸ edge))
  exact ⟨u,v,vu.symm,edge,further⟩

theorem routes (G : Graph 39) (two : G.IsTwoConnected) (dense : 337≤G.edgeCount)
    (part : Fin 39→Bool) (c : Bool) (proper : ∀ i j,G.Adj i j→part i≠part j)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (y z : Fin 39) (hy : y∈side part (!c)) (hz : z∈side part (!c)) (ne : y≠z) :
    (∃ a,G.Adj y a ∧ G.Adj a z) ∨
      ∃ a b h,a≠b ∧ h≠y ∧ h≠z ∧
        G.Adj y a ∧ G.Adj a h ∧ G.Adj h b ∧ G.Adj b z := by
  classical
  by_contra! absent
  have noPair (t : Fin 39) (yt : G.Adj y t) (zt : G.Adj z t) : False :=
    absent.1 t yt (G.symmetric zt)
  have goes {r u : Fin 39} (hr : r∈side part (!c)) (edge : G.Adj r u) : u∈side part c := by
    have first := (member part (!c) r).mp hr
    have second := proper r u edge
    rw [first] at second
    apply (member part c u).mpr
    have opposite : ∀ p b : Bool,(!b)≠p → p=b := by decide +kernel
    exact opposite (part u) c second
  obtain ⟨a₁,a₂,aNe,ya₁,ya₂⟩ := two_neighbors G two y
  obtain ⟨b₁,b₂,bNe,zb₁,zb₂⟩ := two_neighbors G two z
  have notSame {a b : Fin 39} (ya : G.Adj y a) (zb : G.Adj z b) : a≠b :=
    fun eq=>noPair a ya (eq.symm ▸ zb)
  have pairCharge {a b : Fin 39} (ya : G.Adj y a) (zb : G.Adj z b) :
      (side part (!c)).card≤(defects G part c a).card+(defects G part c b).card := by
    have cover : side part (!c)⊆defects G part c a ∪ defects G part c b := by
      intro h hh
      by_cases first : G.Adj a h
      · apply Finset.mem_union_right
        refine defects_spec.mpr ⟨hh,?_⟩
        intro second
        have notY : h≠y := fun eq=>noPair b (G.symmetric (eq ▸ second)) zb
        have notZ : h≠z := fun eq=>noPair a ya (G.symmetric (eq ▸ first))
        exact absent.2 a b h (notSame ya zb) notY notZ ya first (G.symmetric second) (G.symmetric zb)
      exact Finset.mem_union_left _ (defects_spec.mpr ⟨hh,first⟩)
    exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have columnCharge : (side part c).card≤
      (defects G part (!c) y).card+(defects G part (!c) z).card := by
    have cover : side part c⊆defects G part (!c) y ∪ defects G part (!c) z := by
      intro a ha
      by_cases edge : G.Adj y a
      · exact Finset.mem_union_right _ (defects_spec.mpr ⟨by simpa only [Bool.not_not] using ha,noPair a edge⟩)
      exact Finset.mem_union_left _ (defects_spec.mpr ⟨by simpa only [Bool.not_not] using ha,edge⟩)
    exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  let A : Finset (Fin 39) := {a₁,a₂,b₁,b₂}
  let B : Finset (Fin 39) := {y,z}
  have na₁b₁ := notSame ya₁ zb₁
  have na₁b₂ := notSame ya₁ zb₂
  have na₂b₁ := notSame ya₂ zb₁
  have na₂b₂ := notSame ya₂ zb₂
  have sa : A⊆side part c := by
    intro x hx
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact goes hy ya₁
    · exact goes hy ya₂
    · exact goes hz zb₁
    exact goes hz zb₂
  have sb : B⊆side part (!c) := by
    intro x hx
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hx
    exact hx.elim (fun h=>h.symm ▸ hy) (fun h=>h.symm ▸ hz)
  have paid := C13DefectPacking.pays G part proper c A B ∅ ∅ sa sb
    (Finset.empty_subset _) (Finset.empty_subset _) (by simp) (by simp) (by simp)
  simp only [Finset.card_empty,Nat.zero_mul,Nat.add_zero,left,right] at paid
  have nA : A.card=4 := by
    simp [A,Finset.card_insert_of_notMem,aNe,na₁b₁,na₁b₂,na₂b₁,na₂b₂,bNe]
  have nB : B.card=2 := by simp [B,ne]
  rw [nA,nB] at paid
  have rows :
      (∑ x∈A,(defects G part c x).card)=(defects G part c a₁).card+(defects G part c a₂).card+
        (defects G part c b₁).card+(defects G part c b₂).card := by
    simp [A,Finset.sum_insert,aNe,na₁b₁,na₁b₂,na₂b₁,na₂b₂,bNe,Nat.add_assoc]
  have cols : (∑ x∈B,(defects G part (!c) x).card)=(defects G part (!c) y).card+
      (defects G part (!c) z).card := by simp [B,Finset.sum_insert,ne]
  rw [rows,cols] at paid
  have rowOne := pairCharge ya₁ zb₁
  have rowTwo := pairCharge ya₂ zb₂
  omega

#print axioms routes
end Erdos556External.C13Bipartite39ShortReturn
