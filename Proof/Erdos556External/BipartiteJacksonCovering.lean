module
import all Erdos556External.BipartiteJacksonExterior
import Mathlib.Data.Nat.Find

/-! Christian Hissibini. Jackson's short-range cycle statement at
the exact interface consumed by GRS. The exterior count uses only the
cycle edits needed when the opposite side has at most 2k−2 vertices. -/
namespace Erdos556External.BipartiteJacksonCovering

open SimpleGraph Erdos556 BipartiteJacksonConsumer BipartiteJacksonCyclePositions
open BipartiteJacksonRows BipartiteJacksonExterior
open BipartiteDisconnectedGRS (Part)
open BipartiteGRSReduction (population)
open scoped BigOperators Classical
set_option autoImplicit false
universe u

private theorem exterior_count {V : Type u} [Fintype V] {part : V → Bool} {G : SimpleGraph V}
    [DecidableRel G.Adj] {q k : Nat} (qLarge : 2≤q) (qSmall : q<k)
    (proper : ∀ x y,G.Adj x y → part x≠part y)
    (upper : 2+Fintype.card (Part part true)≤2*k)
    (high : ∀ x : Part part false,k≤G.degree x.val)
    (C : PairedCycle G part q) (longest : ¬HasCycle G (2*q+2))
    (x : Part part false) (outsideX : ∀ i,C.left i≠x) : False := by
  classical
  let U : Finset (Part part true) := Finset.univ.image C.right
  let T : Finset (Fin q) := Finset.univ.filter fun i => G.Adj x.val (C.right i).val
  let outX := row G x \ U
  let out (i : Fin q) := row G (C.left i) \ U
  have read {i : Fin q} (h : i∈T) : G.Adj x.val (C.right i).val := (Finset.mem_filter.1 h).2
  have off {y : Part part true} (h : y∉U) : ∀ i,C.right i≠y :=
    fun i same => h (Finset.mem_image.2 ⟨i,Finset.mem_univ _,same⟩)
  have someContact : 0<T.card := by
    by_contra! empty
    have nothing : ∀ i,¬G.Adj x.val (C.right i).val := by
      intro i edge
      have member : i∈T := Finset.mem_filter.2 ⟨Finset.mem_univ _,edge⟩
      exact (not_lt_of_ge empty) (Finset.card_pos.2 ⟨i,member⟩)
    exact zero_contact_impossible qLarge proper upper high C longest x outsideX nothing
  have sizeU : U.card=q := by
    dsimp only [U]
    rw [Finset.card_image_of_injective _ C.right_once,Finset.card_univ,Fintype.card_fin]
  have readOn : T.image C.right=row G x∩U := by
    ext y
    constructor
    · intro found
      obtain ⟨i,member,rfl⟩ := Finset.mem_image.1 found
      exact Finset.mem_inter.2 ⟨(mem_row G x _).2 (read member),
        Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩⟩
    · intro found
      obtain ⟨hit,around⟩ := Finset.mem_inter.1 found
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 around
      exact Finset.mem_image.2 ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,(mem_row G x _).1 hit⟩,rfl⟩
  have onCount : (row G x∩U).card=T.card := by
    rw [←readOn,Finset.card_image_of_injective _ C.right_once]
  have ownerCount : k≤outX.card+T.card := by
    have exactCount := Finset.card_sdiff_add_card_inter (row G x) U
    rw [onCount,row_count G proper] at exactCount
    exact (high x).trans_eq exactCount.symm
  have per (i : Fin q) : k-q≤(out i).card := by
    have inside := Finset.card_le_card (show row G (C.left i)∩U ⊆ U from Finset.inter_subset_right)
    have both := Finset.card_sdiff_add_card_inter (row G (C.left i)) U
    rw [row_count G proper] at both
    have total := high (C.left i)
    change (out i).card+(row G (C.left i)∩U).card=G.degree (C.left i).val at both
    omega
  have mutually : (↑T : Set (Fin q)).PairwiseDisjoint out := by
    intro i hi j hj separated
    apply Finset.disjoint_left.2
    intro y yi yj
    obtain ⟨edgeI,fresh⟩ := Finset.mem_sdiff.1 yi
    obtain ⟨edgeJ,_⟩ := Finset.mem_sdiff.1 yj
    exact successors_disjoint C longest x outsideX separated (read hi) (read hj) y (off fresh)
      ((mem_row G (C.left i) y).1 edgeI) ((mem_row G (C.left j) y).1 edgeJ)
  let family := T.biUnion out
  have outsideOwner : Disjoint outX family := by
    apply Finset.disjoint_left.2
    intro y hy included
    obtain ⟨contact,fresh⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨i,onSide,edge⟩ := Finset.mem_biUnion.1 included
    exact owner_disjoint C longest x outsideX i (read onSide) y (off fresh)
      ((mem_row G x y).1 contact)
      ((mem_row G (C.left i) y).1 (Finset.mem_sdiff.1 edge).1)
  have outsideCycle : Disjoint U (outX∪family) := by
    apply Finset.disjoint_left.2
    intro y hy member
    rcases Finset.mem_union.1 member with inOwner|inFamily
    · exact (Finset.mem_sdiff.1 inOwner).2 hy
    obtain ⟨i,_,found⟩ := Finset.mem_biUnion.1 inFamily
    exact (Finset.mem_sdiff.1 found).2 hy
  have familyCount : T.card*(k-q)≤family.card := by
    have bound := Finset.sum_le_sum (s := T) (fun i _ => per i)
    rw [Finset.sum_const,nsmul_eq_mul] at bound
    rw [show family.card=∑ i ∈ T,(out i).card from Finset.card_biUnion mutually]
    exact bound
  have stock := Finset.card_le_univ (U∪(outX∪family))
  rw [Finset.card_union_of_disjoint outsideCycle,Finset.card_union_of_disjoint outsideOwner,sizeU] at stock
  let h := k-q-1
  have gap : k-q=h+1 := by dsimp only [h];omega
  have positive : h≤T.card*h := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right h (show 1≤T.card by omega)
  rw [gap,Nat.mul_add,Nat.mul_one] at familyCount
  dsimp only [h] at positive familyCount
  omega

/-- The exact short-range covering theorem used by the GRS
large-side deletion. This is a graph theorem on the original vertices. -/
theorem covering_cycles : CoveringCycles.{u} := by
  intro V _ G _ part proper a b k sizeA sizeB two atMost atLeast sizeLimit high
  classical
  have bCount : Fintype.card (Part part true)=b :=
    (Nat.card_eq_fintype_card (α := Part part true)).symm.trans sizeB
  have upper : 2+Fintype.card (Part part true)≤2*k := by rw [bCount];omega
  have highX (x : Part part false) : k≤G.degree x.val := high x.val x.property
  let permits : Nat → Prop := fun q => 2≤q ∧ HasCycle G (2*q)
  have initial : permits 2 := ⟨by omega,seed G proper upper highX (by simpa only [population,sizeA] using two)⟩
  let q := Nat.findGreatest permits a
  have selected : permits q := Nat.findGreatest_spec two initial
  have qCap : q≤a := Nat.findGreatest_le a
  by_cases full : q=a
  · exact full ▸ selected.2
  have shorter : q<a := by omega
  have longest : ¬HasCycle G (2*q+2) := by
    intro longer
    have yes : permits (q+1) := ⟨by have := selected.1;omega,
      (show 2*q+2=2*(q+1) by omega) ▸ longer⟩
    exact Nat.findGreatest_is_greatest (P := permits) (show q<q+1 by omega)
      (show q+1≤a by omega) yes
  obtain ⟨C⟩ := orient_cycle proper selected.1 selected.2
  have leftCount : Fintype.card (Part part false)=a :=
    (Nat.card_eq_fintype_card (α := Part part false)).symm.trans sizeA
  have missing : ∃ x : Part part false,∀ i,C.left i≠x := by
    by_contra! onto
    have bound := Fintype.card_le_of_surjective C.left onto
    rw [leftCount,Fintype.card_fin] at bound
    omega
  obtain ⟨x,outside⟩ := missing
  exact False.elim (exterior_count selected.1 (by omega) proper upper highX C longest x outside)

#check covering_cycles
#print axioms covering_cycles

end Erdos556External.BipartiteJacksonCovering
