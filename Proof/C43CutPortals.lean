module
import all C47CutContactStock
import all C43TerminalRoute
import all C51RankedJoinPath

namespace Erdos556External.C43CutPortals
open Erdos556 SimpleGraph OddWindows RamseyC9 SeparatorGeometry EvenSeparatorInsertion Finset
open scoped Classical BigOperators
universe u
set_option autoImplicit false

private noncomputable def bad {n : Nat} {D : Type u} [Fintype D] (G : Graph n) (A : Finset (Fin n))
    (φ : D ↪ Fin n) : Finset D := univ.filter (fun z => A.card≤(missed G A (φ z)).card+1)

private theorem count_bad {n h : Nat} {D : Type u} [Fintype D] (G : Graph n)
    (A S : Finset (Fin n)) (φ : D ↪ Fin n) (onS : ∀ x,φ x∈S) (stock : 2≤A.card)
    (budget : (∑ x∈S,(missed G A x).card)≤h) : (bad G A φ).card≤h/(A.card-1) := by
  classical
  let badPorts := bad G A φ
  let E := badPorts.map φ
  have inS : E⊆S := by
    intro z hz
    obtain ⟨port,_,rfl⟩ := mem_map.mp hz
    exact onS port
  have each (z : Fin n) (hz : z∈E) : A.card-1≤(missed G A z).card := by
    obtain ⟨port,worse,rfl⟩ := mem_map.mp hz
    have estimate := (mem_filter.mp worse).2
    omega
  have charge : (bad G A φ).card*(A.card-1)≤h := calc
    _ = ∑ _∈E,(A.card-1) := by simp [E,badPorts,Nat.mul_comm]
    _ ≤ ∑ z∈E,(missed G A z).card := sum_le_sum each
    _ ≤ ∑ z∈S,(missed G A z).card := sum_le_sum_of_subset_of_nonneg inS (fun _ _ _=>Nat.zero_le _)
    _ ≤ h := budget
  exact (Nat.le_div_iff_mul_le (by omega)).mpr charge

private theorem one_contact {n : Nat} (G : Graph n) (A : Finset (Fin n)) (s x : Fin n)
    (room : (missed G A s).card+2≤A.card) : ∃ a∈A,a≠x ∧ G.Adj s a := by
  classical
  by_contra! absent
  have counted : A⊆insert x (missed G A s) := by
    intro a ha
    by_cases same : a=x
    · exact mem_insert.mpr (Or.inl same)
    exact mem_insert_of_mem (missed_iff.mpr ⟨ha,absent a ha same⟩)
  have lower := card_le_card counted
  have upper := card_insert_le x (missed G A s)
  omega

private theorem links {n : Nat} {D : Type u} [Fintype D] (G : Graph n) (A : Finset (Fin n))
    (φ : D ↪ Fin n) (u v : D) (goodU : u∉bad G A φ) (goodV : v∉bad G A φ) :
    ∃ a∈A,∃ b∈A,a≠b ∧ G.Adj (φ u) a ∧ G.Adj (φ v) b := by
  classical
  have room (w : D) (good : w∉bad G A φ) : (missed G A (φ w)).card+2≤A.card := by
    by_contra! denied
    apply good
    exact mem_filter.mpr ⟨mem_univ w,by omega⟩
  obtain ⟨a,ha,_,ua⟩ := one_contact G A (φ u) (φ u) (room u goodU)
  obtain ⟨b,hb,different,vb⟩ := one_contact G A (φ v) a (room v goodV)
  exact ⟨a,ha,b,hb,different.symm,ua,vb⟩

def Portal {V : Type u} {G : SimpleGraph V} {D : Set V}
    (B : (G.induce Dᶜ).ConnectedComponent) {n : Nat} (ambient : Graph n) (A : Finset (Fin n))
    (φ : D ↪ Fin n) (lo hi : Nat) : Prop :=
  ∃ (s t : D) (x y : B),s≠t ∧ Contact B s x ∧ Contact B t y ∧
    (∃ a∈A,∃ b∈A,a≠b ∧ ambient.Adj (φ t) a ∧ ambient.Adj (φ s) b) ∧
    ∃ q : Nat,lo≤q ∧ q≤hi ∧ Nonempty (ComponentPath B.toSimpleGraph q x y)

private theorem name_routes {V : Type u} {G : SimpleGraph V} {D : Set V} [Fintype D]
    (B : (G.induce Dᶜ).ConnectedComponent) {n k lo hi : Nat} (ambient : Graph n) (A : Finset (Fin n))
    (φ : D ↪ Fin n) (E : C47CutContactStock.Contacts B k (bad ambient A φ))
    (route : C43TerminalRoute.Routed B.toSimpleGraph (univ.map E.ends) lo hi) :
    Portal B ambient A φ lo hi := by
  obtain ⟨x,xE,y,yE,xy,q,lower,upper,walk⟩ := route
  obtain ⟨i,_,rfl⟩ := mem_map.mp xE
  obtain ⟨j,_,rfl⟩ := mem_map.mp yE
  have ne : E.ports i≠E.ports j := fun eq=>xy (congrArg E.ends (E.ports.injective eq))
  exact ⟨E.ports i,E.ports j,E.ends i,E.ends j,ne,E.touches i,E.touches j,
    links ambient A φ _ _ (E.good j) (E.good i),q,lower,upper,walk⟩

theorem far {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
    (B C : (G.induce Dᶜ).ConnectedComponent) (separate : B≠C)
    (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    {n δ h lower : Nat} (ambient : Graph n) (A S : Finset (Fin n)) (φ : D ↪ Fin n)
    (onS : ∀ x,φ x∈S) (stock : 2≤A.card) (degree : 2≤δ)
    (budget : (∑ x∈S,(missed ambient A x).card)≤h) (dense : Nat.card B<6*(δ+1))
    (minimum : ∀ x : B,δ≤@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj x)
    (ready : (lower=2 ∧ 4+h/(A.card-1)<D.ncard) ∨
      (lower=3 ∧ 12+h/(A.card-1)<D.ncard ∧ 6≤δ ∧ Nat.card B<6*δ)) :
    Portal B ambient A φ lower 14 := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let : Fintype D := Fintype.ofFinite D
  have many : δ+1≤Nat.card B := by
    obtain ⟨x⟩ := B.connected_toSimpleGraph.nonempty
    have bound := degree_below_order B.toSimpleGraph x
    have low := minimum x
    omega
  have stockGood := count_bad ambient A S φ onS stock budget
  rw [Nat.card_eq_fintype_card] at dense
  rcases ready with ⟨rfl,room⟩ | ⟨rfl,room,wide,sparse⟩
  · obtain ⟨E⟩ := C47CutContactStock.choose G D B C separate minimal (bad ambient A φ)
      (k:=3) (by omega) (by omega)
    exact name_routes B ambient A φ E (C43TerminalRoute.two B.toSimpleGraph minimum dense
      B.connected_toSimpleGraph E.ends)
  rw [Nat.card_eq_fintype_card] at sparse
  obtain ⟨E⟩ := C47CutContactStock.choose G D B C separate minimal (bad ambient A φ)
    (k:=7) (by omega) (by omega)
  exact name_routes B ambient A φ E (C43TerminalRoute.three B.toSimpleGraph minimum dense sparse
    B.connected_toSimpleGraph (univ.map E.ends) (by simp))

theorem near {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
    (B C : (G.induce Dᶜ).ConnectedComponent) (separate : B≠C)
    (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    {n δ h contacts : Nat} (ambient : Graph n) (A S : Finset (Fin n)) (φ : D ↪ Fin n)
    (onS : ∀ x,φ x∈S) (stock : 2≤A.card) (degree : contacts≤δ+1)
    (budget : (∑ x∈S,(missed ambient A x).card)≤h) (dense : Nat.card B<contacts*(δ+1))
    (minimum : ∀ x : B,δ≤@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj x)
    (ready : 2*(contacts-1)+h/(A.card-1)<D.ncard) : Portal B ambient A φ 1 2 := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let : Fintype D := Fintype.ofFinite D
  have many : δ+1≤Nat.card B := by
    obtain ⟨x⟩ := B.connected_toSimpleGraph.nonempty
    have bound := degree_below_order B.toSimpleGraph x
    have low := minimum x
    omega
  have stockGood := count_bad ambient A S φ onS stock budget
  rw [Nat.card_eq_fintype_card] at dense
  obtain ⟨E⟩ := C47CutContactStock.choose G D B C separate minimal (bad ambient A φ)
    (k:=contacts) (by omega) (by omega)
  exact name_routes B ambient A φ E (C43TerminalRoute.close_pair B.toSimpleGraph minimum dense E.ends)

#print axioms far
#print axioms near
end Erdos556External.C43CutPortals
