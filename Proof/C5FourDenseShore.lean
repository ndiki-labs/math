module
public meta import Lean.PrivateName
import all C5IndependentNearMatching

/-! In a pentagon-free graph, a vertex outside four vertices that each miss at
most one of the other three vertices attaches to at most two of the four.
If the four vertices form a clique, there is at most one attachment. -/
namespace Erdos556External.C5FourDenseShore

open RamseyC12 C12ShortCircumference C5NeighbourhoodEdges C5ArrangeMatching C5ExteriorSideCounts
open scoped BigOperators
set_option autoImplicit false

macro "fourShoreCycle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

def AtMostOneMissing {n : Nat} (G : Graph n) (Z : Finset (Fin n)) : Prop :=
  ∀ ⦃a b c⦄, a∈Z → b∈Z → c∈Z → a≠b → a≠c → b≠c →
    ¬(relation G).Adj a b → (relation G).Adj a c

theorem of_no_three_matching {n : Nat} (G : Graph n) (Z : Finset (Fin n))
    (noThree : ∀ U : Finset (Fin n), U⊆Z → U.card=3 → ¬UniqueNeighbour (relation G) U) :
    AtMostOneMissing G Z := by
  classical
  let H := relation G
  intro a b c ha hb hc ab ac bc noAB
  by_contra noAC
  let A : Finset (Fin n) := {a}
  let B : Finset (Fin n) := {b,c}
  have goodA := C5ZeroAttachmentReserve.two_vertices H A (by simp [A])
  have goodB := C5ZeroAttachmentReserve.two_vertices H B (by simp [B,bc])
  have good := C5ZeroAttachmentReserve.union_matching H A B goodA goodB (by
    intro x hx y hy
    have eq : x=a := Finset.mem_singleton.mp hx
    rcases Finset.mem_insert.mp hy with rfl|eqY
    · simpa [eq] using noAB
    simpa [eq,Finset.mem_singleton.mp eqY] using noAC)
  apply noThree (A∪B) _ _ good
  · simp [A,B,Finset.insert_subset_iff,ha,hb,hc]
  have same : A∪B = {a,b,c} := by ext x; simp [A,B,or_left_comm,or_assoc,or_comm]
  simp [same,ab,ac,bc]

private theorem closes {n : Nat} (G : Graph n) (Z : Finset (Fin n))
    (avoid : ¬G.ContainsCycle 5) {p q r s x : Fin n}
    (qZ : q∈Z) (rZ : r∈Z) (outside : x∉Z)
    (pr : p≠r) (ps : p≠s) (qs : q≠s)
    (pq : (relation G).Adj p q) (qr : (relation G).Adj q r) (rs : (relation G).Adj r s)
    (xp : (relation G).Adj x p) (xs : (relation G).Adj x s) : False :=
  avoid ((fourShoreCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
    G p q r s x pq qr rs ((relation G).symmetric xs) xp pr ps qs
    (fun same=>outside (same ▸ qZ)) (fun same=>outside (same ▸ rZ)))

theorem cap {n : Nat} (G : Graph n) (Z : Finset (Fin n)) (four : Z.card=4)
    (nearly : AtMostOneMissing G Z) (avoid : ¬G.ContainsCycle 5) (x : Fin n) (outside : x∉Z) :
    G.degreeIn Z.toList x≤2 := by
  classical
  let H := relation G
  let T := Z.filter (fun a=>G.adj x a=true)
  rw [degree_card]
  change T.card≤2
  by_contra! many
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<T.card)
  obtain ⟨c,hc,cb⟩ := Finset.exists_mem_ne
    (by rw [Finset.card_erase_of_mem ha];omega : 1<(T.erase a).card) b
  have ca := (Finset.mem_erase.mp hc).1
  have cT : c∈T := (Finset.mem_erase.mp hc).2
  have aZ : a∈Z := (Finset.mem_filter.mp ha).1
  have bZ : b∈Z := (Finset.mem_filter.mp hb).1
  have cZ : c∈Z := (Finset.mem_filter.mp cT).1
  have xa : H.Adj x a := (Finset.mem_filter.mp ha).2
  have xb : H.Adj x b := (Finset.mem_filter.mp hb).2
  have xc : H.Adj x c := (Finset.mem_filter.mp cT).2
  let A : Finset (Fin n) := {a,b,c}
  have aSize : A.card=3 := by simp [A,ab,ca.symm,cb.symm]
  have aIn : A⊆Z := by simp [A,Finset.insert_subset_iff,aZ,bZ,cZ]
  obtain ⟨d,hd⟩ := Finset.card_pos.mp
    (by have := Finset.card_sdiff_add_card_eq_card aIn; omega : 0<(Z\A).card)
  have dZ := (Finset.mem_sdiff.mp hd).1
  have da : d≠a := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : a∈A))
  have db : d≠b := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : b∈A))
  have dc : d≠c := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : c∈A))
  have make {p q r : Fin n} (pZ : p∈Z) (qZ : q∈Z) (rZ : r∈Z)
      (dp : d≠p) (dq : d≠q) (dr : d≠r) (pq : p≠q) (pr : p≠r) (qr : q≠r)
      (dP : H.Adj d p) (dQ : H.Adj d q)
      (xp : H.Adj x p) (xq : H.Adj x q) (xr : H.Adj x r) : False := by
    by_cases toP : H.Adj r p
    · exact closes G Z avoid pZ dZ outside dr.symm qr.symm pq
        toP (H.symmetric dP) dQ xr xq
    have toQ := nearly rZ pZ qZ pr.symm qr.symm pq toP
    exact closes G Z avoid qZ dZ outside dr.symm pr.symm pq.symm
      toQ (H.symmetric dQ) dP xr xp
  by_cases toA : H.Adj d a
  · by_cases toB : H.Adj d b
    · exact make aZ bZ cZ da db dc ab ca.symm cb.symm toA toB xa xb xc
    have toC := nearly dZ bZ cZ db dc cb.symm toB
    exact make aZ cZ bZ da dc db ca.symm ab cb toA toC xa xc xb
  have toB := nearly dZ aZ bZ da db ab toA
  have toC := nearly dZ aZ cZ da dc ca.symm toA
  exact make bZ cZ aZ db dc da cb.symm ab.symm ca toB toC xb xc xa

theorem complete_of_six {n : Nat} (G : Graph n) (Z : Finset (Fin n))
    (four : Z.card=4) (six : G.edgeCountIn Z.toList=6) :
    ∀ ⦃a b⦄, a∈Z → b∈Z → a≠b → (relation G).Adj a b := by
  classical
  intro a b aZ bZ ab
  by_contra noAB
  let A : Finset (Fin n) := {a,b}
  let R := Z\A
  have aSize : A.card=2 := by simp [A,ab]
  have aIn : A⊆Z := by simp [A,Finset.insert_subset_iff,aZ,bZ]
  have rSize : R.card=2 := by
    have split := Finset.card_sdiff_add_card_eq_card aIn
    change R.card+A.card=Z.card at split
    omega
  have cutCap : G.cutCount A.toList R.toList≤4 := by
    rw [cut_sum]
    have term (x : Fin n) (_ : x∈A) : G.degreeIn R.toList x≤2 := by
      rw [degree_card,←rSize]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    calc
      _ ≤ A.card • 2 := Finset.sum_le_card_nsmul _ _ _ term
      _ = 4 := by rw [aSize]; decide
  have emptyA : G.edgeCountIn A.toList=0 := by
    apply no_edges
    intro x hx y hy
    apply Bool.eq_false_of_not_eq_true
    intro edge
    have xMem := Finset.mem_toList.mp hx
    have yMem := Finset.mem_toList.mp hy
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at xMem yMem
    rcases xMem with rfl|rfl <;> rcases yMem with rfl|rfl
    · exact (relation G).loopless _ edge
    · exact noAB edge
    · exact noAB ((relation G).symmetric edge)
    exact (relation G).loopless _ edge
  have rCap := G.edgeCountIn_le_pairBudget R.toList
  rw [Finset.length_toList,rSize] at rCap
  change G.edgeCountIn R.toList≤1 at rCap
  have edges := edge_split G A R Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset aIn,emptyA,six] at edges
  omega

theorem complete_cap {n : Nat} (G : Graph n) (Z : Finset (Fin n)) (four : Z.card=4)
    (six : G.edgeCountIn Z.toList=6) (avoid : ¬G.ContainsCycle 5) (x : Fin n) (outside : x∉Z) :
    G.degreeIn Z.toList x≤1 := by
  classical
  let H := relation G
  let T := Z.filter (fun a=>G.adj x a=true)
  rw [degree_card]
  change T.card≤1
  by_contra! many
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp many
  have aZ : a∈Z := (Finset.mem_filter.mp ha).1
  have bZ : b∈Z := (Finset.mem_filter.mp hb).1
  let A : Finset (Fin n) := {a,b}
  have aSize : A.card=2 := by simp [A,ab]
  have aIn : A⊆Z := by simp [A,Finset.insert_subset_iff,aZ,bZ]
  obtain ⟨c,hc,d,hd,cd⟩ := Finset.one_lt_card.mp
    (by have := Finset.card_sdiff_add_card_eq_card aIn; omega : 1<(Z\A).card)
  have cZ := (Finset.mem_sdiff.mp hc).1
  have dZ := (Finset.mem_sdiff.mp hd).1
  have ca : c≠a := fun eq=>(Finset.mem_sdiff.mp hc).2 (eq.symm ▸ (by simp [A] : a∈A))
  have cb : c≠b := fun eq=>(Finset.mem_sdiff.mp hc).2 (eq.symm ▸ (by simp [A] : b∈A))
  have da : d≠a := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : a∈A))
  have db : d≠b := fun eq=>(Finset.mem_sdiff.mp hd).2 (eq.symm ▸ (by simp [A] : b∈A))
  have complete := complete_of_six G Z four six
  exact closes G Z avoid cZ dZ outside da.symm ab cb
    (complete aZ cZ ca.symm) (complete cZ dZ cd) (complete dZ bZ db)
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

#print axioms of_no_three_matching
#print axioms cap
#print axioms complete_cap
end Erdos556External.C5FourDenseShore
