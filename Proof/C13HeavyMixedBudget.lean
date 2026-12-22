module
public meta import Lean.PrivateName
import all C13HeavyPentagonBudget
import all C13TwoTerminalWindows
import all C13FiveLeastEvenReturns
import all C13WideMixedBudget
import all C13OddRimOppositeContacts

/-! Christian Hissibini, private. Use the heavy matching on the pentagon
prefix of the actual order-46 deletion chain. -/
namespace Erdos556External.C13HeavyMixedBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain C13TerminalCutNumbers
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open C13PentagonPartitionBudget (image)
open C13HeavyPentagonBudget (heavyPack)
open C13ShortMarkedPaths (Routes)
open C13WideSuffixBudget (reducedCut)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "heavyExtension%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13MixedPentagonBudget name.getId))

macro "heavyPlain%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order43Ledger name.getId))

def packing (p : Nat) (tail : List Nat) : Nat :=
  heavyPack p+tail.sum+crossCycles tail+p*(2*tail.sum)

theorem account {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail))
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (prefixRate suffixRate : Nat)
    (prefixBound : ∀ r : Rim G 5,Disjoint (Set.range r.vertices) (Set.range L) →
      directed G (image r.vertices) (image L)≤prefixRate)
    (suffixBound : ∀ {u : Nat} (A : Fin u ↪ Fin n) (B : Fin m ↪ Fin u),
      B.trans A=L → Chain (G.induced A A.injective) m B tail →
      (G.induced A A.injective).edgeCount≤(G.induced L L.injective).edgeCount+
        tail.sum+crossCycles tail+tail.length*suffixRate) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+p*prefixRate+tail.length*suffixRate := by
  classical
  obtain ⟨u,A,B,front,back,same⟩ := C13ChainPrefix.split chain _ _ rfl
  let F := G.induced A A.injective
  have mass := C13TerminalCharges.Chain.size back
  have delta : u-m=tail.sum := by omega
  have remaining := suffixBound A B same back
  change F.edgeCount≤_ at remaining
  have leading := C13HeavyPentagonBudget.accounts G A front shorter avoid (prefixRate+2*tail.sum)
    (fun r apartA=>by
    have apartL : Disjoint (Set.range r.vertices) (Set.range L) := Set.disjoint_left.mpr (by
      intro x hx hl
      obtain ⟨i,rfl⟩ := hl
      exact Set.disjoint_left.mp apartA hx ⟨B i,DFunLike.congr_fun same i⟩)
    have larger := (heavyExtension% Erdos556External.C13MixedPentagonBudget.extend_cut)
      G r A L B same apartA shorter prefixRate (prefixBound r apartL)
    rwa [delta] at larger)
  change G.edgeCount≤F.edgeCount+heavyPack p+p*(prefixRate+2*tail.sum) at leading
  rw [Nat.mul_add] at leading
  unfold packing
  omega

theorem same_shores {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail)) (small : ∀ k∈tail,k≤11)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uRoutes : Routes (relation (G.induced L L.injective)) U)
    (vRoutes : Routes (relation (G.induced L L.injective)) V) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+
      (p+tail.length)*reducedCut m U.card V.card := by
  let rate := reducedCut m U.card V.card
  have h := account G L tail chain shorter avoid rate rate
    (fun r clean=>C13PurePentagonBudget.cut G r L shorter avoid clean U V apart
      (fun x hx y hy diff=>uRoutes x hx y hy diff 8 (by decide) (by decide) (by decide))
      (fun x hx y hy diff=>vRoutes x hx y hy diff 8 (by decide) (by decide) (by decide))) (by
    intro u A B same actual
    let F := G.induced A A.injective
    have avoids : ¬F.ContainsCycle 13 := by
      rintro ⟨f,inj,edges⟩
      exact avoid ⟨A ∘ f,A.injective.comp inj,edges⟩
    change Routes (relation (G.induced L L.injective)) U at uRoutes
    have pull (S : Finset (Fin m)) (paths : Routes (relation (G.induced L L.injective)) S) :
        Routes (relation (F.induced B B.injective)) S := by
      change Routes (relation (G.induced (B.trans A) (B.trans A).injective)) S
      rwa [same]
    have cap := C13WideSuffixBudget.account actual U V apart avoids small (pull U uRoutes) (pull V vRoutes)
    change F.edgeCount≤(G.induced (B.trans A) (B.trans A).injective).edgeCount+
      tail.sum+crossCycles tail+tail.length*rate at cap
    rwa [same] at cap)
  change _≤_+(p+tail.length)*rate
  rw [Nat.add_mul]
  omega

private theorem plain_suffix {n m u : Nat} (G : Graph n) (L : Fin m ↪ Fin n)
    (tail : List Nat) (A : Fin u ↪ Fin n) (B : Fin m ↪ Fin u) (same : B.trans A=L)
    (chain : Chain (G.induced A A.injective) m B tail) :
    (G.induced A A.injective).edgeCount≤(G.induced L L.injective).edgeCount+
      tail.sum+crossCycles tail+tail.length*(2*m) := by
  have h := (heavyPlain% Erdos556External.C13Order43Ledger.plain_original) chain
  change (G.induced A A.injective).edgeCount≤(G.induced (B.trans A) (B.trans A).injective).edgeCount+
    tail.sum+crossCycles tail+tail.length*(2*m) at h
  rwa [same] at h

theorem coarse {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail))
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+(p+tail.length)*(2*m) := by
  have h := account G L tail chain shorter avoid (2*m) (2*m)
    (fun r clean=>C13PentagonTerminalContacts.coarse G r L shorter clean) (plain_suffix G L tail)
  rw [Nat.add_mul]
  omega

theorem two_windows {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail))
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (windows : C13TwoTerminalWindows.Windows (relation (G.induced L L.injective))) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+
      (p+tail.length)*(2*m)-2*p := by
  have h := account G L tail chain shorter avoid (2*m-2) (2*m)
    (fun r clean=>C13TwoTerminalWindows.charge G r L shorter avoid clean windows) (plain_suffix G L tail)
  have mFit : 10≤m := by simpa using Fintype.card_le_of_injective windows.vertex windows.vertex.injective
  have charging : p*(2*m-2)=p*(2*m)-2*p := by rw [Nat.mul_sub_left_distrib,Nat.mul_comm p 2]
  have retained : 2*p≤p*(2*m) := by
    rw [Nat.mul_comm 2 p]
    exact Nat.mul_le_mul_left p (by omega)
  rw [charging] at h
  rw [Nat.add_mul]
  omega

#print axioms account
#print axioms same_shores
#print axioms two_windows
end Erdos556External.C13HeavyMixedBudget
