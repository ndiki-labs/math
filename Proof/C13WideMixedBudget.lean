module
public meta import Lean.PrivateName
import all C13WideSuffixBudget

/-! Christian Hissibini, private. Combine the nine-edge packing of
the pentagon prefix with the actual remaining shortest odd cycles. -/
namespace Erdos556External.C13WideMixedBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13TerminalChain C13TerminalCutNumbers
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open C13PentagonPartitionBudget (image)
open C13WidePentagonBudget (widePack)
open C13WideSuffixBudget (reducedCut)
open C13ShortMarkedPaths (Routes)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "wideExtension%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13MixedPentagonBudget name.getId))

def packing (p : Nat) (tail : List Nat) : Nat :=
  widePack p+tail.sum+crossCycles tail+p*(2*tail.sum)

theorem account {n m p : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail))
    (small : ∀ k∈tail,k≤11)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (U V : Finset (Fin m)) (apart : Disjoint U V)
    (uRoutes : Routes (relation (G.induced L L.injective)) U)
    (vRoutes : Routes (relation (G.induced L L.injective)) V) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+
      (p+tail.length)*reducedCut m U.card V.card := by
  classical
  obtain ⟨u,A,B,front,back,same⟩ := C13ChainPrefix.split chain _ _ rfl
  let F := G.induced A A.injective
  have avoids : ¬F.ContainsCycle 13 := by
    rintro ⟨f,inj,edges⟩
    exact avoid ⟨A ∘ f,A.injective.comp inj,edges⟩
  have bEdges : (F.induced B B.injective).edgeCount=(G.induced L L.injective).edgeCount := by
    change (G.induced (B.trans A) (B.trans A).injective).edgeCount=_
    rw [same]
  have restrict (S : Finset (Fin m)) (paths : Routes (relation (G.induced L L.injective)) S) :
      Routes (relation (F.induced B B.injective)) S := by
    change Routes (relation (G.induced (B.trans A) (B.trans A).injective)) S
    rwa [same]
  let bound := reducedCut m U.card V.card
  have mass := C13TerminalCharges.Chain.size back
  have delta : u-m=tail.sum := by omega
  have remaining := C13WideSuffixBudget.account back U V apart avoids small (restrict U uRoutes) (restrict V vRoutes)
  change F.edgeCount≤(F.induced B B.injective).edgeCount+tail.sum+crossCycles tail+tail.length*bound at remaining
  rw [bEdges] at remaining
  have leading := C13WidePentagonBudget.accounts G A front shorter avoid (bound+2*tail.sum) (fun r apartA=>by
    have apartL : Disjoint (Set.range r.vertices) (Set.range L) := Set.disjoint_left.mpr (by
      intro x hx hl
      obtain ⟨i,rfl⟩ := hl
      exact Set.disjoint_left.mp apartA hx ⟨B i,DFunLike.congr_fun same i⟩)
    have term := C13PurePentagonBudget.cut G r L shorter avoid apartL U V apart
      (fun x hx y hy diff=>uRoutes x hx y hy diff 8 (by decide) (by decide) (by decide))
      (fun x hx y hy diff=>vRoutes x hx y hy diff 8 (by decide) (by decide) (by decide))
    have larger := (wideExtension% Erdos556External.C13MixedPentagonBudget.extend_cut)
      G r A L B same apartA shorter bound term
    rwa [delta] at larger)
  change G.edgeCount≤F.edgeCount+widePack p+p*(bound+2*tail.sum) at leading
  change G.edgeCount≤(G.induced L L.injective).edgeCount+packing p tail+(p+tail.length)*bound
  rw [Nat.mul_add] at leading
  rw [Nat.add_mul]
  unfold packing
  omega

#print axioms account
end Erdos556External.C13WideMixedBudget
