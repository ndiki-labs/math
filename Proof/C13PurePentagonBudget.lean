module
public meta import Lean.PrivateName
import all C13EightEdgeShore
import all C13Order44PureNumbers
import all C13Order43Ledger

/-! Christian Hissibini, private. Sum the attachment savings in the
actual terminal graph across the removed pentagons. -/
namespace Erdos556External.C13PurePentagonBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open C13Order44PureNumbers (pack)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "contactLedger%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))
macro "polygonPairs%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order43Ledger name.getId))

abbrev Paths {n : Nat} (H : RamseyC9.Graph n) (U : Finset (Fin n)) : Prop :=
  ∀ x∈U,∀ y∈U,x≠y → Nonempty (H.SimplePath 8 x y)

theorem cut {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (clean : Disjoint (Set.range r.vertices) (Set.range label))
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uPaths : Paths (relation (G.induced label label.injective)) U)
    (vPaths : Paths (relation (G.induced label label.injective)) V) :
    directed G (image r.vertices) (image label)≤2*m-(U.card-1)-(V.card-1) := by
  classical
  let Z := Finset.univ \ (U∪V)
  have full : (U∪V)∪Z=Finset.univ := by
    ext z
    by_cases h : z∈U∪V <;> simp [Z,h]
  have apartZ : Disjoint (U∪V) Z := Finset.disjoint_left.mpr
    (fun _ hu hz=>(Finset.mem_sdiff.mp hz).2 hu)
  have count := Finset.card_union_of_disjoint apartZ
  rw [full,Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint apart] at count
  have two (x : Fin m) : (touches r (label x)).card≤2 :=
    at_most_two_contacts G r (by decide) (by decide) shorter _ (fun j equal=>
      Set.disjoint_left.mp clean ⟨j,equal⟩ ⟨x,rfl⟩)
  have zPay := Finset.sum_le_sum (s:=Z) (fun x _=>two x)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at zPay
  have pay (W : Finset (Fin m)) (paths : Paths (relation (G.induced label label.injective)) W) :
      (∑ x∈W,(touches r (label x)).card)≤2*W.card-(W.card-1) := by
    by_cases empty : W.card=0
    · simp [Finset.card_eq_zero.mp empty]
    have bound := C13PentagonEightContacts.charge G r label shorter avoid clean W paths
    omega
  have uPay := pay U uPaths
  have vPay := pay V vPaths
  rw [(contactLedger% Erdos556External.C13PentagonTerminalContacts.count_on),←full,
    Finset.sum_union apartZ,Finset.sum_union apart]
  omega

theorem account {n m t : Nat} (G : Graph n) (label : Fin m ↪ Fin n)
    (chain : C13TerminalChain.Chain G m label (List.replicate t 5))
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (charge : Nat) (bound : ∀ r : Rim G 5,
      Disjoint (Set.range r.vertices) (Set.range label) →
      directed G (image r.vertices) (image label)≤charge) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+pack t+t*charge := by
  classical
  obtain ⟨family,apart,terminal,cover⟩ := C13PentagonPartitionBudget.realize chain
  have physical := C13PentagonPartitionBudget.account G family label shorter avoid apart terminal cover
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound (family i) (terminal i))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at all
  have exactPack : 10*t+(9*(t*(t-1))+2*(t/2))=2*pack t := by
    have prod := (polygonPairs% Erdos556External.C13Order43Ledger.twice_pairs) t
    have times := congrArg (9*·) prod
    change 9*(2*(t*(t-1)/2))=9*(t*(t-1)) at times
    rw [←times]
    unfold pack
    omega
  have aligned : 2*G.edgeCount≤2*(G.induced label label.injective).edgeCount+
      (10*t+(9*(t*(t-1))+2*(t/2)))+
      2*(∑ i : Fin t,directed G (image (family i).vertices) (image label)) := by omega
  rw [exactPack] at aligned
  omega

#print axioms cut
#print axioms account
end Erdos556External.C13PurePentagonBudget
