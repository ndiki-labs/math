module
public meta import Lean.PrivateName
import all C13NineEdgePacking
import all C13PurePentagonBudget

/-! Christian Hissibini, private. Use the actual matching of nine-edge
cuts in the edge partition of a chain of pentagons. -/
namespace Erdos556External.C13WidePentagonBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "pentLedger%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonPartitionBudget name.getId))
macro "widePairs%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order43Ledger name.getId))

noncomputable local instance {ι : Type} [Fintype ι] : Fintype (Option ι) :=
  C13PentagonPartitionBudget.optionFintype

def widePack (t : Nat) : Nat := 5*t+8*(t*(t-1)/2)+2*(t/2)

theorem account {n m t : Nat} (G : Graph n) (family : Fin t→Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices))
    (terminal : ∀ i,Disjoint (Set.range (family i).vertices) (Set.range label))
    (cover : (Finset.univ : Finset (Option (Fin t))).biUnion (block family label)=Finset.univ) :
    2*G.edgeCount≤2*(G.induced label label.injective).edgeCount+
      10*t+(8*(t*(t-1))+4*(t/2))+
      2*(∑ i : Fin t,directed G (image (family i).vertices) (image label)) := by
  classical
  have allApart {i j : Option (Fin t)} (different : i≠j) :
      Disjoint (block family label i) (block family label j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    cases i with
    | none =>
      cases j with
      | none => exact different rfl
      | some j =>
        have atLeft : x∈Set.range label := by simpa [block,image] using hx
        have atRight : x∈Set.range (family j).vertices := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (terminal j) atRight atLeft
    | some i =>
      have atLeft : x∈Set.range (family i).vertices := by simpa [block,image] using hx
      cases j with
      | none =>
        have atRight : x∈Set.range label := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (terminal i) atLeft atRight
      | some j =>
        have atRight : x∈Set.range (family j).vertices := by simpa [block,image] using hy
        exact Set.disjoint_left.mp (apart fun eq=>different (congrArg some eq)) atLeft atRight
  have total := C13PartitionEdgeLedger.partition G (block family label) @allApart cover
  rw [(pentLedger% Erdos556External.C13PentagonPartitionBudget.option_sum) (fun i=>∑ j : Option (Fin t),directed G (block family label i) (block family label j))] at total
  have first (i : Fin t) :
      (∑ j : Option (Fin t),directed G (block family label (some i)) (block family label j))=
      (∑ j : Fin t,directed G (image (family i).vertices) (image (family j).vertices))+
        directed G (image (family i).vertices) (image label) := (pentLedger% Erdos556External.C13PentagonPartitionBudget.option_sum) _
  have last :
      (∑ j : Option (Fin t),directed G (block family label none) (block family label j))=
      (∑ j : Fin t,directed G (image label) (image (family j).vertices))+directed G (image label) (image label) :=
    (pentLedger% Erdos556External.C13PentagonPartitionBudget.option_sum) _
  simp_rw [first,last,Finset.sum_add_distrib] at total
  have mirror : (∑ i : Fin t,directed G (image label) (image (family i).vertices))=
      ∑ i : Fin t,directed G (image (family i).vertices) (image label) :=
    Finset.sum_congr rfl (fun i _=>symmetric G _ _)
  rw [mirror,diagonal,(pentLedger% Erdos556External.C13PentagonPartitionBudget.induce_eq)] at total
  let score (i j : Fin t) := directed G (image (family i).vertices) (image (family j).vertices)
  have self (i : Fin t) : score i i≤10 := by
    unfold score
    rw [diagonal,(pentLedger% Erdos556External.C13PentagonPartitionBudget.induce_eq)]
    have bound := C13ShortestOddRim.rim_ceiling G (family i) (by decide) shorter
    omega
  have split (i : Fin t) : (∑ j : Fin t,score i j)=(∑ j∈Finset.univ.erase i,score i j)+score i i :=
    (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ _)).symm
  have crossing (i j : Fin t) : score i j=C13PentagonCutMatching.count (family i) (family j) :=
    C13PartitionEdgeLedger.rim_cross (family i) (family j)
  have cross := C13NineEdgePacking.directed_budget G family shorter avoid apart
  simp_rw [←crossing] at cross
  have internal := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>self i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at internal
  change 2*G.edgeCount=(∑ i : Fin t,∑ j : Fin t,score i j)+_+(_+_) at total
  simp_rw [split,Finset.sum_add_distrib] at total
  omega

theorem accounts {n m t : Nat} (G : Graph n) (label : Fin m ↪ Fin n)
    (chain : C13TerminalChain.Chain G m label (List.replicate t 5))
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (charge : Nat) (bound : ∀ r : Rim G 5,
      Disjoint (Set.range r.vertices) (Set.range label) →
      directed G (image r.vertices) (image label)≤charge) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+widePack t+t*charge := by
  classical
  obtain ⟨family,apart,terminal,cover⟩ := C13PentagonPartitionBudget.realize chain
  have physical := account G family label shorter avoid apart terminal cover
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound (family i) (terminal i))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at all
  have exactPack : 10*t+(8*(t*(t-1))+4*(t/2))=2*widePack t := by
    have prod := (widePairs% Erdos556External.C13Order43Ledger.twice_pairs) t
    have times := congrArg (8*·) prod
    change 8*(2*(t*(t-1)/2))=8*(t*(t-1)) at times
    rw [←times]
    unfold widePack
    omega
  have aligned : 2*G.edgeCount≤2*(G.induced label label.injective).edgeCount+
      (10*t+(8*(t*(t-1))+4*(t/2)))+
      2*(∑ i : Fin t,directed G (image (family i).vertices) (image label)) := by omega
  rw [exactPack] at aligned
  omega

#print axioms accounts
end Erdos556External.C13WidePentagonBudget
