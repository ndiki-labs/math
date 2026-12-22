module
public meta import Lean.PrivateName
import all C13PentagonPartitionBudget

/-! Christian Hissibini, private. Use the retained paths of the actual
terminal cut to charge its attachments to each removed pentagon. -/
namespace Erdos556External.C13PentagonTerminalContacts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open C13TerminalCharges (shoreCharge)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "rimContactRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonCutMatching name.getId))

private theorem count_on {n m : Nat} {G : Graph n} (r : Rim G 5)
    (label : Fin m ↪ Fin n) (W : Finset (Fin m)) :
    directed G (image r.vertices) (W.map label)=∑ i∈W,(touches r (label i)).card := by
  classical
  unfold directed
  simp only [Finset.sum_map]
  rw [Finset.sum_comm (f:=fun i j=>if G.adj (r.vertices i) (label j) then (1 : Nat) else 0)]
  exact Finset.sum_congr rfl (fun i _=>
    ((rimContactRow% Erdos556External.C13PentagonCutMatching.as_sum) r (label i)).symm)

theorem coarse {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5)
    (disjoint : Disjoint (Set.range r.vertices) (Set.range label)) :
    directed G (image r.vertices) (image label)≤2*m := by
  rw [count_on]
  have two (i : Fin m) :
      (touches r (label i)).card≤2 :=
    at_most_two_contacts G r (by decide) (by decide) shorter _ (fun j equal=>
      Set.disjoint_left.mp disjoint ⟨j,equal⟩ ⟨i,rfl⟩)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>two i)
  simpa [Nat.mul_comm] using sum

theorem marked {n m : Nat} (G : Graph n) (r : Rim G 5) (label : Fin m ↪ Fin n)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (disjoint : Disjoint (Set.range r.vertices) (Set.range label))
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uPaths : C13TerminalSafe.Routes (relation (G.induced label label.injective)) U [5])
    (vPaths : C13TerminalSafe.Routes (relation (G.induced label label.injective)) V [5]) :
    directed G (image r.vertices) (image label)≤shoreCharge m U.card V.card := by
  classical
  obtain ⟨E,_⟩ := exists_exterior G r (by decide) shorter
  have outsideLabel (i : Fin m) : outside r (label i) := fun j equal=>
    Set.disjoint_left.mp disjoint ⟨j,equal⟩ ⟨i,rfl⟩
  choose preimage equals using (fun i=>E.exhaustive (label i) (outsideLabel i))
  have once : Function.Injective preimage := by
    intro i j same
    exact label.injective ((equals i).symm.trans ((congrArg E.label same).trans (equals j)))
  let embed : Fin m ↪ Fin (n-5) := ⟨preimage,once⟩
  have same : embed.trans E.label=label := by
    apply Function.Embedding.ext
    intro i
    exact equals i
  have route (W : Finset (Fin m))
      (paths : C13TerminalSafe.Routes (relation (G.induced label label.injective)) W [5]) :
      (∑ i∈W,(touches r (label i)).card)≤W.card+(if W.card=1 then 1 else 0) := by
    have compare : C13TerminalSafe.Routes (relation (E.graph.induced embed embed.injective)) W [5] := by
      change C13TerminalSafe.Routes (relation (G.induced (embed.trans E.label) (embed.trans E.label).injective)) W [5]
      rwa [same]
    obtain ⟨_,_,_,budget⟩ := C13TerminalRimContacts.good_shore G r E embed
      (by decide) (by decide) (by decide) shorter avoid W (compare 5 List.mem_cons_self)
    change (∑ i∈W,(touches r (E.label (preimage i))).card)≤W.card+(if W.card=1 then 1 else 0) at budget
    simpa only [equals] using budget
  have uPay := route U uPaths
  have vPay := route V vPaths
  let Z := Finset.univ\(U∪V)
  have full : (U∪V)∪Z=Finset.univ := by ext z; by_cases b : z∈U∪V <;> simp [Z,b]
  have split : Disjoint (U∪V) Z := Finset.disjoint_left.mpr (fun _ hu hz=>(Finset.mem_sdiff.mp hz).2 hu)
  have room := Finset.card_union_of_disjoint split
  rw [full,Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint apart] at room
  have zPay : (∑ i∈Z,(touches r (label i)).card)≤Z.card*2 := by
    have sum := Finset.sum_le_sum (s:=Z) (fun i _=>at_most_two_contacts G r (by decide) (by decide) shorter _
      (outsideLabel i))
    simpa using sum
  rw [count_on,←full,Finset.sum_union split,Finset.sum_union apart]
  unfold shoreCharge
  omega

set_option pp.fullNames true in
#check @marked
#print axioms coarse
#print axioms marked

end Erdos556External.C13PentagonTerminalContacts
