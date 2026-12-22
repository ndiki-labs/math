module
public meta import Lean.PrivateName
import all C13Order43Numbers

/-! Christian Hissibini, private. Realize the improved order-43 edge budget
on the actual removed rims and terminal graph. -/
namespace Erdos556External.C13Order43Ledger

open RamseyC12 C12RostaRed C13ShortestOddRim C13TerminalChain C13TerminalSafe
open C13TerminalCutNumbers C13Order43Numbers
open C12ShortCircumference (relation)
open C13TerminalCharges (shoreCharge)
open C13PartitionEdgeLedger (directed)
open C13PentagonPartitionBudget (image)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem twice_pairs (t : Nat) : 2*(t*(t-1)/2)=t*(t-1) := by
  by_cases zero : t=0
  · simp [zero]
  have even : (t*(t-1))%2=0 := by
    rw [Nat.mul_mod]
    by_cases parity : t%2=0
    · simp [parity]
    have before : (t-1)%2=0 := by omega
    simp [before]
  omega

private theorem apply_pack {m : Nat} {G : Graph 43} {label : Fin m ↪ Fin 43} (f : Frame)
    (chain : Chain G m label f.removed) (pure : f.removed=List.replicate f.removed.length 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (charge : Nat)
    (cap : ∀ (R : C12RostaFrame.Rim G 5),
      Disjoint (Set.range R.vertices) (Set.range label) →
      directed G (image R.vertices) (image label)≤charge) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+packing f+f.removed.length*charge := by
  have aligned : Chain G m label (List.replicate f.removed.length 5) := pure ▸ chain
  obtain ⟨family,apart,terminal,cover⟩ := C13PentagonPartitionBudget.realize aligned
  have ledger := C13PentagonPartitionBudget.account G family label shorter avoid apart terminal cover
  have each := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cap (family i) (terminal i))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at each
  let t := f.removed.length
  have edgeTerm : packing f=5*t+9*(t*(t-1)/2)+t/2 := by
    unfold packing
    rw [if_pos pure]
  have product : 9*(t*(t-1))=2*(9*(t*(t-1)/2)) := by
    calc
      _ = 9*(2*(t*(t-1)/2)) := congrArg (9*·) (twice_pairs t).symm
      _ = _ := by rw [←Nat.mul_assoc,Nat.mul_comm 9 2,Nat.mul_assoc]
  change 2*G.edgeCount≤2*(G.induced label label.injective).edgeCount+
    10*t+(9*(t*(t-1))+2*(t/2))+2*(∑ i : Fin t,directed G (image (family i).vertices) (image label)) at ledger
  change (∑ i : Fin t,directed G (image (family i).vertices) (image label))≤t*charge at each
  change G.edgeCount≤(G.induced label label.injective).edgeCount+packing f+t*charge
  rw [product] at ledger
  rw [edgeTerm]
  omega

macro "order43Doubled%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalCharges name.getId))

private theorem plain_original {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      lengths.sum+crossCycles lengths+lengths.length*(2*m) := by
  induction chain with
  | @stop n G =>
    let identity := Function.Embedding.refl (Fin n)
    have order : (List.finRange n).map identity=List.finRange n := List.map_id _
    have counts := G.edgeCountIn_induced identity identity.injective (List.finRange n)
    rw [order,Graph.edgeCountIn_finRange,Graph.edgeCountIn_finRange] at counts
    simpa [crossCycles] using counts.symm.le
  | @cut n k m G r E label lengths odd large small edges rest ih =>
    have mass := C13TerminalCharges.Chain.size rest
    have cap := C13TerminalRemoval.cap E odd large small
    have twice := (order43Doubled% Erdos556External.C13TerminalCharges.doubled) lengths
    change G.edgeCount≤(E.graph.induced label label.injective).edgeCount+
      (k::lengths).sum+crossCycles (k::lengths)+(k::lengths).length*(2*m)
    simp only [List.sum_cons,crossCycles,twice,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem plain {m : Nat} {G : Graph 43} {label : Fin m ↪ Fin 43} (f : Frame)
    (size : f.left=m) (chain : Chain G m label f.removed)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      packing f+2*f.left*f.removed.length := by
  by_cases pure : f.removed=List.replicate f.removed.length 5
  · have paid := apply_pack f chain pure shorter avoid (2*m)
      (fun R apart=>C13PentagonTerminalContacts.coarse G R label shorter apart)
    rwa [size,Nat.mul_comm (2*m)] 
  have generic := plain_original chain
  unfold packing
  rw [if_neg pure,size,Nat.mul_comm (2*m)]
  omega

theorem retained {m : Nat} {G : Graph 43} {label : Fin m ↪ Fin 43} (f : Frame)
    (size : f.left=m) (chain : Chain G m label f.removed)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (small : ∀ k∈f.removed,k≤11)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uPaths : Routes (relation (G.induced label label.injective)) U f.removed)
    (vPaths : Routes (relation (G.induced label label.injective)) V f.removed) :
    G.edgeCount≤(G.induced label label.injective).edgeCount+
      packing f+f.removed.length*shoreCharge f.left U.card V.card := by
  rw [size]
  by_cases pure : f.removed=List.replicate f.removed.length 5
  · have hasPentagon : 5∈f.removed ∨ f.removed=[] := by
      have large : f.removed.length=0 ∨ 0<f.removed.length := by omega
      rcases large with empty|has
      · exact .inr (List.length_eq_zero_iff.mp empty)
      exact .inl (pure.symm ▸ List.mem_replicate.mpr ⟨by omega,rfl⟩)
    have forOne (W : Finset (Fin m)) (R : Routes (relation (G.induced label label.injective)) W f.removed) :
        Routes (relation (G.induced label label.injective)) W [5] ∨ f.removed=[] := by
      rcases hasPentagon with hit | none
      · left
        intro k hk
        have same := List.mem_singleton.mp hk
        rw [same]
        exact R 5 hit
      exact .inr none
    rcases forOne U uPaths with uYes|empty
    · rcases forOne V vPaths with vYes|empty
      · apply apply_pack f chain pure shorter avoid
        intro R clean
        exact C13PentagonTerminalContacts.marked G R label shorter avoid clean U V apart uYes vYes
      · have eq := (C13PentagonResidualCut.no_removal (empty ▸ chain)).2
        omega
    · have eq := (C13PentagonResidualCut.no_removal (empty ▸ chain)).2
      omega
  unfold packing
  rw [if_neg pure]
  simpa only [Nat.add_assoc] using C13TerminalCharges.account chain U V apart avoid small uPaths vPaths

set_option pp.fullNames true in
#check @retained
#print axioms plain
#print axioms retained

end Erdos556External.C13Order43Ledger
