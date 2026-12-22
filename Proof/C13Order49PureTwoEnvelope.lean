module
public meta import Lean.PrivateName
import all C13ColourOrder49PureTwoFrontier
import all C13Order49Pair26
import all C13PentagonMotifCheck0

/-! The actual two-pentagon cut has a middle interval of defects.
The lower endpoint uses the untouched stable triple, and the upper
bounds depend on the real cut between the two pentagons. -/
namespace Erdos556External.C13Order49PureTwoEnvelope

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain C13BipartiteDefects
open C13PentagonPartitionBudget (block image)
open C13Order49JointShoreRoutes (Same)
open C13RimCutContacts (count)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation edge_count)
open Erdos556.OddWindows (Path)
open C13ColourOrder49PureTwoFrontier (TwoPentagonsTerminal)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

macro "olderPureReserve%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49HeptagonJointLedger name.getId))

theorem stable_bound {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n}
    (chain : Chain G m L [5,5]) (U : Finset (Fin m))
    (stable : StableCap (relation G) 20) (short : MissingShorterOdd G 5)
    (avoid : ¬G.ContainsCycle 13) (paths : Same (relation (G.induced L L.injective)) U)
    (independent : ∀ x∈U,∀ y∈U,¬(relation (G.induced L L.injective)).Adj x y) : U.card≤17 := by
  classical
  obtain ⟨S,stock,disjoint,free⟩ := (olderPureReserve% Erdos556External.C13Order49HeptagonJointLedger.reserve) chain U avoid (by simp) paths
  have six : 6≤S.card := by change 6≤S.card at stock;omega
  obtain ⟨T,sub,size,tIndependent⟩ := (olderPureReserve% Erdos556External.C13Order49HeptagonJointLedger.stable_three) G short S six
  let W := U.map L
  have apart : Disjoint T W := disjoint.mono sub (Finset.map_subset_map.mpr (Finset.subset_univ U))
  have wIndependent (x : Fin n) (hx : x∈W) (y : Fin n) (hy : y∈W) :
      ¬(relation G).Adj x y := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact independent a ha b hb
  have together (x : Fin n) (hx : x∈T∪W) (y : Fin n) (hy : y∈T∪W) :
      ¬(relation G).Adj x y := by
    rcases Finset.mem_union.mp hx with xt|xw <;> rcases Finset.mem_union.mp hy with yt|yw
    · exact tIndependent x xt y yt
    · obtain ⟨v,atU,rfl⟩ := Finset.mem_map.mp yw
      exact free x (sub xt) v atU
    · obtain ⟨v,atU,rfl⟩ := Finset.mem_map.mp xw
      exact fun e=>free y (sub yt) v atU ((relation G).symmetric e)
    exact wIndependent x xw y yw
  have maximum := stable (T∪W) together
  rw [Finset.card_union_of_disjoint apart,size,show W.card=U.card from Finset.card_map _] at maximum
  omega

def upper (cut : Nat) : Nat := if cut=0 then 120 else 114+cut

private def firstUpper (cut : Nat) : Nat := if cut≤1 then 134+cut else 122+cut

private theorem upper_checked (cut : Fin 11) : ∀ d : Fin 165,
    let q := C13Order48PathOrders.order 19 20 (380-d.val)
    let c := C13LateWindowSchedule.credit 2 (if 2≤cut.val then 0 else 2) q
    392≤380-d.val+10+cut.val+(156-c)→d.val≤firstUpper cut.val := by
  fin_cases cut <;> decide +kernel

private theorem initial_short {n m : Nat} {G : Graph n} {L : Fin m ↪ Fin n} {suffix : List Nat}
    (chain : Chain G m L (5::suffix)) : MissingShorterOdd G 5 := by
  cases chain
  assumption

private theorem stable_cost (mode : Fin 3) :
    C13Order49JointShoreRoutes.Ready 20 19 (49+mode.val) (3+mode.val) 3 ∧
    ∀ u : Fin 21,∀ v : Fin 20,u.val≤17→v.val≤17→
      ¬C13Order47OppositeCharge.debt (19-(3+mode.val+3))
        (20-C13Order49JointShoreRoutes.rightThreshold (49+mode.val) (3+mode.val) 3)
        (20-u.val) (19-v.val)≤49+mode.val := by
  fin_cases mode <;> decide +kernel

def Bounded {n : Nat} {G : Graph n} (T : TwoPentagonsTerminal G) : Prop :=
    let W := T.terminal.terminal.witness.witness.witness
    let defect := 380-(G.induced W.label W.label.injective).edgeCount
    52≤defect ∧
    ∀ P : Fin 2→Rim G 5,
      (∀ {i j},i≠j→Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) →
      (∀ i,Disjoint (Set.range (P i).vertices) (Set.range W.label)) →
      (Finset.univ : Finset (Option (Fin 2))).biUnion (block P W.label)=Finset.univ →
      defect≤upper (count (P 0) (P 1))

theorem bounds {n : Nat} {G : Graph n} (T : TwoPentagonsTerminal G)
    (order : n=49) (dense : 392≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) : Bounded T := by
  classical
  subst n
  unfold Bounded
  intro W defect
  let L := W.label
  let J := G.induced L L.injective
  let H := relation J
  have chain : Chain G W.frame.left L [5,5] := T.sequence ▸ W.chain
  have short := initial_short chain
  have mass := C13TerminalCharges.Chain.size chain
  have remain : W.frame.left=39 := by change 49=W.frame.left+10 at mass;omega
  have sizes : (side W.part W.c).card+(side W.part (!W.c)).card=39 :=
    (size_sum W.part W.c).trans remain
  have sorted := W.sorted
  have largest := W.largest
  have a : (side W.part W.c).card=19 := by omega
  have b : (side W.part (!W.c)).card=20 := by omega
  have hE : H.edgeCount=J.edgeCount := edge_count _
  have edges := oriented H W.part W.proper W.c
  change H.edgeCount+_=_
    at edges
  rw [hE,a,b] at edges
  change J.edgeCount+_=380 at edges
  have linked : defect=380-J.edgeCount := rfl
  have e : J.edgeCount=380-defect := by rw [linked];omega
  refine ⟨?_,?_⟩
  · by_contra! low
    let mode : Fin 3 := ⟨defect-49,by omega⟩
    have upperD : defect≤49+mode.val := by dsimp [mode];omega
    have fit : C13Order49JointShoreRoutes.Ready (side W.part (!W.c)).card
        (side W.part (!!W.c)).card (49+mode.val) (3+mode.val) 3 := by
      rw [Bool.not_not,b,a]
      exact (stable_cost mode).1
    obtain ⟨S⟩ := C13Order49JointShoreRoutes.recruit H W.part (!W.c) W.proper
      (49+mode.val) (3+mode.val) 3 (by rw [Bool.not_not,b,a,hE];exact upperD) fit
    have independentLeft (x : Fin W.frame.left) (hx : x∈S.left) (y : Fin W.frame.left) (hy : y∈S.left) :
        ¬H.Adj x y := independent H W.part W.proper (!W.c) _ (S.leftSide hx) _ (S.leftSide hy)
    have independentRight (x : Fin W.frame.left) (hx : x∈S.right) (y : Fin W.frame.left) (hy : y∈S.right) :
        ¬H.Adj x y := independent H W.part W.proper (!!W.c) _ (S.rightSide hx) _ (S.rightSide hy)
    have lowL := stable_bound chain S.left stable short avoid S.leftOnly independentLeft
    have lowR := stable_bound chain S.right stable short avoid S.rightOnly independentRight
    have cost := S.debt
    rw [Bool.not_not,b,a] at cost
    exact (stable_cost mode).2 ⟨S.left.card,by omega⟩ ⟨S.right.card,by omega⟩ lowL lowR cost
  intro P apart clean cover
  have cut : count (P 0) (P 1)≤10 :=
    C13PentagonCutMatching.count_at_most_ten G _ _ short (apart (by decide))
  have plain := C13LateTwoWindowLedger.exact_cuts G P L short @apart clean cover
  have raw : (∑ x : Fin W.frame.left,
    (C13Order47AttachmentSums.charge (P 0) L x+C13Order47AttachmentSums.charge (P 1) L x))≤156 := by
    calc
      _ ≤ ∑ _x : Fin W.frame.left, 4 := by
        apply Finset.sum_le_sum
        intro x _
        exact Nat.add_le_add (C13Order47AttachmentSums.cap G (P 0) L short (clean 0) x)
          (C13Order47AttachmentSums.cap G (P 1) L short (clean 1) x)
      _ = 156 := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,remain]
  have dFit : defect<165 := by rw [e] at plain;omega
  let q := C13Order48PathOrders.order 19 20 J.edgeCount
  obtain ⟨walk⟩ : Nonempty (Path H.Adj q) :=
    by
      have loaded := C13Order48PathOrders.recruit J W.part W.c W.proper sorted (by omega)
      simpa only [a,b] using loaded
  have qFit : q≤49 := by
    have v := Fintype.card_le_of_injective walk.vertex walk.injective
    simp only [Fintype.card_fin] at v
    omega
  have yes : 0<q := by
    unfold q C13Order48PathOrders.order
    split
    · omega
    have lower (xs : List Nat) (s : Nat) : s≤xs.foldl max s := by
      induction xs generalizing s with
      | nil => exact le_rfl
      | cons x rest ih => exact (Nat.le_max_left _ _).trans (ih _)
    exact Nat.lt_of_lt_of_le (by decide) (lower _ _)
  have window := C13LateTwoWindowLedger.charge_windows G P L short avoid @apart clean walk yes qFit
  rw [show 4*W.frame.left=156 by rw [remain],show q=C13Order48PathOrders.order 19 20 (380-defect) by dsimp only [q]; rw [e]] at window
  have budget : 392≤380-defect+10+count (P 0) (P 1)+
     (156-C13LateWindowSchedule.credit 2 (if 2≤count (P 0) (P 1) then 0 else 2)
        (C13Order48PathOrders.order 19 20 (380-defect))) := by
    rw [e] at plain
    omega
  have preliminary := upper_checked ⟨count (P 0) (P 1),by omega⟩ ⟨defect,dFit⟩ budget
  change defect≤firstUpper (count (P 0) (P 1)) at preliminary
  have bounded : defect≤135 := by
    unfold firstUpper at preliminary
    split at preliminary <;> omega
  have edgeFloor : BipartiteComponentBudget.bound (12 : ℚ) ((side W.part W.c).card : ℚ)
      ((side W.part (!W.c)).card : ℚ)<J.edgeCount := by
    rw [a,b]
    change BipartiteComponentBudget.bound (12 : ℚ) (19 : ℚ) (20 : ℚ)<(J.edgeCount : ℚ)
    rw [show BipartiteComponentBudget.bound (12 : ℚ) (19 : ℚ) (20 : ℚ)=240 by decide +kernel]
    exact_mod_cast (show 240<J.edgeCount by omega)
  obtain ⟨shortWalk⟩ := C13LateTerminalPath.recruit J W.part W.c W.proper sorted 12 (by decide) edgeFloor
  change G.edgeCount≤J.edgeCount+10+count (P 0) (P 1)+_ at plain
  have apart01 : Disjoint (Set.range (P 0).vertices) (Set.range (P 1).vertices) := apart (by decide)
  by_cases empty : count (P 0) (P 1)=0
  · rw [upper,ite_eq_left empty]
    have checked := C13PentagonMotifCheck0.checked 26 (by decide) (by decide)
    have one := C13PentagonMotifCharges.single G (P 0) (P 1) L apart01
      (clean 0) (clean 1) short avoid shortWalk (by decide) checked
    have two := C13PentagonMotifCharges.single G (P 1) (P 0) L apart01.symm
      (clean 1) (clean 0) short avoid shortWalk (by decide) checked
    rw [show C13PentagonMotifWindows.credit 0 26=17 by decide +kernel,
      show 2*W.frame.left=78 by rw [remain]] at one two
    rw [Finset.sum_add_distrib,empty] at plain
    omega
  rw [upper,ite_eq_right empty]
  have least := C13Order49Pair26.one_edge G (P 0) (P 1) L apart01
      (clean 0) (clean 1) (Nat.pos_of_ne_zero empty) short avoid shortWalk
  rw [show 4*W.frame.left=156 by rw [remain]] at least
  omega

#print axioms stable_bound
#print axioms bounds
end Erdos556External.C13Order49PureTwoEnvelope
