module
import all C13TerminalChain
import all C13TerminalRimContacts
import all C13CycleReserve
import all TriangleFreeStableSize

/-! Christian Hissibini, private. Stable vertices on the removed rims
are recruited in the graph of the original block, outside the anchors
of a retained shore of the actual terminal cut. -/
namespace Erdos556External.C13TerminalSafe

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13TerminalChain
set_option autoImplicit false

def Independent {n : Nat} (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ x∈S,∀ y∈S,¬(relation G).Adj x y

def Routes {m : Nat} (G : RamseyC9.Graph m) (U : Finset (Fin m)) (lengths : List Nat) : Prop :=
  ∀ k∈lengths,∀ x∈U,∀ y∈U,x≠y → ∀ l,13-k≤l → l≤10 → l%2=0 →
    Nonempty (G.SimplePath l x y)

theorem reserve {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) (U : Finset (Fin m)) (avoid : ¬G.ContainsCycle 13)
    (small : ∀ k∈lengths,k≤11) (routes : Routes (relation (G.induced label label.injective)) U lengths) :
    ∃ T : Finset (Fin n), (lengths.map (fun k=>k-2)).sum≤T.card ∧
      Disjoint T (U.map label) ∧ (∀ x∈T,∀ y∈U.map label,¬(relation G).Adj x y) ∧
      ∀ k∈lengths, ∃ S⊆T,k/2≤S.card ∧ Independent G S := by
  classical
  induction chain with
  | stop =>
    exact ⟨∅,by simp,by simp,by simp,by simp⟩
  | @cut n k m G r E label lengths odd large shorter edges rest ih =>
    have tailSmall (h : Nat) (hh : h∈lengths) := small h (List.mem_cons_of_mem k hh)
    have tailRoutes : Routes (relation (E.graph.induced label label.injective)) U lengths :=
      fun h hh=>routes h (List.mem_cons_of_mem k hh)
    obtain ⟨T,size,apart,clean,sets⟩ :=
      ih U (C13TerminalRemoval.lift_avoid E avoid) tailSmall tailRoutes
    obtain ⟨M,cap,anchors,_⟩ := C13TerminalRimContacts.good_shore G r E label odd large
      (small k List.mem_cons_self) shorter avoid U (routes k List.mem_cons_self)
    let A := (Finset.univ \ M).map r.vertices
    let B := T.map E.label
    have disjoint : Disjoint A B := Finset.disjoint_left.mpr (by
      intro x ha hb
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b,_,same⟩ := Finset.mem_map.mp hb
      exact E.fresh b a same.symm)
    have aCount : k-2≤A.card := by
      have exactCount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
      rw [Finset.card_univ,Fintype.card_fin] at exactCount
      rw [Finset.card_map]
      omega
    refine ⟨A∪B,?_,?_,?_,?_⟩
    · have bCount : B.card=T.card := Finset.card_map E.label
      rw [Finset.card_union_of_disjoint disjoint,bCount]
      simp only [List.map_cons,List.sum_cons]
      omega
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨y,yIn,rfl⟩ := Finset.mem_map.mp hy
      rcases Finset.mem_union.mp hx with ha | hb
      · obtain ⟨a,_,same⟩ := Finset.mem_map.mp ha
        exact E.fresh (label y) a same
      obtain ⟨b,hb,same⟩ := Finset.mem_map.mp hb
      exact Finset.disjoint_left.mp apart hb
        (Finset.mem_map.mpr ⟨y,yIn,E.label.injective same.symm⟩)
    · intro x xIn y yIn linked
      obtain ⟨j,jIn,rfl⟩ := Finset.mem_map.mp yIn
      rcases Finset.mem_union.mp xIn with ha | hb
      · obtain ⟨a,aIn,rfl⟩ := Finset.mem_map.mp ha
        exact (Finset.mem_sdiff.mp aIn).2
          (anchors j jIn ((touches_iff r _ _).mpr linked))
      obtain ⟨b,bIn,rfl⟩ := Finset.mem_map.mp hb
      exact clean b bIn (label j) (Finset.mem_map.mpr ⟨j,jIn,rfl⟩) linked
    intro h hh
    rcases List.mem_cons.mp hh with rfl | tail
    · obtain ⟨S,card,safe,stable⟩ := C13CycleReserve.recruit G r odd shorter M cap
      refine ⟨S.map r.vertices,?_,by rw [Finset.card_map,card],?_⟩
      · intro z hz
        obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨a,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp safe ha⟩,rfl⟩)
      intro a ha b hb edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact Bool.false_ne_true ((stable i hi j hj).symm.trans edge)
    obtain ⟨S,inside,card,stable⟩ := sets h tail
    refine ⟨S.map E.label,?_,by rwa [Finset.card_map],?_⟩
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a,inside ha,rfl⟩)
    intro a ha b hb edge
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact stable i hi j hj edge

#print axioms reserve

end Erdos556External.C13TerminalSafe
