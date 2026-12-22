module
import all C7TwoColourRamsey

/-! A catalogue of forced seven-edge cycles on labelled Hamiltonian
rims. The certificate partitions the remaining chords into classes in
which at most one chord can occur. -/
namespace Erdos556External.C7HamiltonianCatalogue

open RamseyC9
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Word (n : Nat) := List (Fin n)

def canon {n : Nat} (a b : Fin n) : Edge n := if a≤b then (a,b) else (b,a)

def rim {n : Nat} : List (Edge n) := (List.finRange n).map fun i=>canon i (cycleStep i 1)

def position {n : Nat} [NeZero n] (word : Word n) (i : Fin 7) : Fin n :=
  word.getD i.val 0

def Seven {n : Nat} [NeZero n] (word : Word n) (legs : List (Edge n)) : Prop :=
  Function.Injective (position word) ∧ ∀ i,canon (position word i) (position word (cycleStep i 1))∈legs

instance {n : Nat} [NeZero n] (word : Word n) (legs : List (Edge n)) : Decidable (Seven word legs) := by
  unfold Seven Function.Injective
  infer_instance

structure Catalogue (n : Nat) where
  anchor : Option (Edge n)
  groups : List (List (Edge n))
  blocked : List (Edge n × Word n)
  clashes : List ((Edge n × Edge n) × Word n)

def base {n : Nat} (C : Catalogue n) : List (Edge n) := rim ++ C.anchor.toList

def Sound {n : Nat} [NeZero n] (C : Catalogue n) : Prop :=
  (∀ entry∈C.blocked,Seven entry.2 (entry.1 :: base C)) ∧
  (∀ entry∈C.clashes,Seven entry.2 (entry.1.1 :: entry.1.2 :: base C)) ∧
  (∀ bins∈C.groups,∀ e∈bins,∀ f∈bins,e≠f →
      ∃ t∈C.clashes,t.1=(e,f) ∨ t.1=(f,e)) ∧
  (∀ p∈edgePairs n,p∈base C ∨ (∃ t∈C.blocked,t.1=p) ∨ ∃ bin∈C.groups,p∈bin)

def checked {n : Nat} [NeZero n] (C : Catalogue n) : Bool :=
  C.blocked.all (fun e=>decide (Seven e.2 (e.1 :: base C))) &&
  C.clashes.all (fun e=>decide (Seven e.2 (e.1.1 :: e.1.2 :: base C))) &&
  C.groups.all (fun group=>group.all (fun e=>group.all (fun f=>
    decide (e=f) || C.clashes.any (fun t=>decide (t.1=(e,f) ∨ t.1=(f,e)))))) &&
  (edgePairs n).all (fun p=>decide (p∈base C) || C.blocked.any (fun t=>decide (t.1=p)) ||
    C.groups.any (fun bin=>decide (p∈bin)))

theorem sound_of_checked {n : Nat} [NeZero n] (C : Catalogue n) (h : checked C=true) : Sound C := by
  simp only [checked,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨blocked,clashes⟩,pair⟩,cover⟩ := h
  exact ⟨blocked,clashes,fun g hg e he f hf ne=>(pair g hg e he f hf).resolve_left ne,
    fun p hp=>by rcases cover p hp with (mem|missing)|bin
                 · exact .inl mem
                 · exact .inr (.inl missing)
                 exact .inr (.inr bin)⟩

def EdgePresent {n : Nat} (G : Graph n) (e : Edge n) : Prop := G.Adj e.1 e.2

private theorem as_edge {n : Nat} (G : Graph n) {x y : Fin n} :
    EdgePresent G (canon x y) ↔ G.Adj x y := by
  unfold canon EdgePresent
  split
  · rfl
  exact ⟨G.symmetric,G.symmetric⟩

theorem realise {n : Nat} [NeZero n] (G : Graph n) {word : Word n} {legs : List (Edge n)}
    (verified : Seven word legs) (haveEdge : ∀ e∈legs,EdgePresent G e) :
    ExteriorBlockReduction.ContainsExact G 7 :=
  ⟨position word,verified.1,fun j=>(as_edge G).mp (haveEdge _ (verified.2 j))⟩

theorem rim_present {n : Nat} (G : Graph n) (edges : ∀ i,G.Adj i (cycleStep i 1)) :
    ∀ e∈(rim : List (Edge n)),EdgePresent G e := by
  intro e h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact (as_edge G).mpr (edges i)

theorem edge_cap {n : Nat} [NeZero n] (G : Graph n) (C : Catalogue n) (verified : Sound C)
    (edges : ∀ i,G.Adj i (cycleStep i 1))
    (known : ∀ e∈C.anchor.toList,EdgePresent G e)
    (unique : (edgePairs n).Nodup) (absent : ¬ExteriorBlockReduction.ContainsExact G 7) :
    G.edgeCount≤n+C.anchor.toList.length+C.groups.length := by
  classical
  obtain ⟨blocked,clashes,pairs,cover⟩ := verified
  have baseEdges : ∀ e∈base C,EdgePresent G e := by
    intro e h
    rcases List.mem_append.mp h with left|right
    · exact rim_present G edges _ left
    exact known e right
  have maxOne (L : List (Edge n)) (listed : L∈C.groups) :
      (L.toFinset.filter (EdgePresent G)).card≤1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨aL,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨bL,eb⟩ := Finset.mem_filter.mp hb
    by_contra ne
    obtain ⟨t,loc,h|h⟩ := pairs L listed a (List.mem_toFinset.mp aL) b (List.mem_toFinset.mp bL) ne
    · apply absent (realise G (clashes t loc) ?_)
      intro e he
      rw [h] at he
      simp only [List.mem_cons] at he
      rcases he with rfl|rfl|rest
      · exact ea
      · exact eb
      exact baseEdges _ rest
    apply absent (realise G (clashes t loc) ?_)
    intro e he
    rw [h] at he
    simp only [List.mem_cons] at he
    rcases he with rfl|rfl|rest
    · exact eb
    · exact ea
    exact baseEdges _ rest
  let F := (edgePairs n).filter fun e=>decide (EdgePresent G e)
  have eCount : G.edgeCount=F.length := by
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter]
    rfl
  have positive : F.Nodup := List.filter_sublist.nodup unique
  have eCard : G.edgeCount=F.toFinset.card := eCount.trans (List.toFinset_card_of_nodup positive).symm
  let B := C.groups.toFinset.biUnion fun word=>word.toFinset.filter (EdgePresent G)
  have included : F.toFinset⊆(base C).toFinset∪B := by
    intro e he
    obtain ⟨present,edge⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    have adj : EdgePresent G e := of_decide_eq_true edge
    rcases cover e present with eligible|⟨t,ht,eq⟩|⟨bin,hb,mem⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr eligible)
    · exfalso
      apply absent (realise G (blocked t ht) ?_)
      intro a ha
      rw [eq] at ha
      rcases List.mem_cons.mp ha with rfl|good
      · exact adj
      exact baseEdges a good
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨bin,List.mem_toFinset.mpr hb,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,adj⟩⟩)
  have bSize : B.card≤C.groups.length := by
    calc
      B.card ≤ ∑ bin∈C.groups.toFinset,(bin.toFinset.filter (EdgePresent G)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _∈C.groups.toFinset,(1 : Nat) :=
        Finset.sum_le_sum (fun c hc=>maxOne c (List.mem_toFinset.mp hc))
      _ ≤ C.groups.length := by simpa using List.toFinset_card_le C.groups
  have head : (base C).toFinset.card≤n+C.anchor.toList.length := by
    have h := List.toFinset_card_le (base C)
    simpa [base,rim] using h
  rw [eCard]
  exact (Finset.card_le_card included).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add head bSize))

#print axioms edge_cap
end Erdos556External.C7HamiltonianCatalogue
