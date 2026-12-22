module
public meta import Lean.PrivateName
import all C13CliqueSevenCircumference
import all C13BrandtOutsideDegree
import all C13HamiltonianTarget

/-! Christian Hissibini, private. The strict non-bipartite ceiling
for the actual C13-free remainder of a long return. -/
namespace Erdos556External.C13CliqueSevenNonBipartite

open RamseyC12
open C12ShortCircumference (relation edge_count)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "circumferenceSum%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSevenCircumference
    `Erdos556External.C13CliqueSevenCircumference.combine))

private theorem long_cycle {n : Nat} (G : RamseyC9.Graph n)
    (dense : 6*(n-1)<G.edgeCount) : G.HasCycleAtLeast 13 := by
  by_contra! noLong
  have small : ∀ q : Fin 13,2*(RamseyC9.edgePairs q.val).length≤12*(q.val-1) := by decide +kernel
  have block {s : Nat} (H : RamseyC9.Graph s) (size : 13≤s) (two : H.IsTwoConnected)
      (short : ¬H.HasCycleAtLeast 13) : 2*H.edgeCount≤12*(s-1) := by
    have bound := KopylovOdd.kopylov_odd (m:=6) H (by decide) size two short
    have six : Nat.choose 6 2=15 := by decide
    have eleven : Nat.choose 11 2=55 := by decide
    norm_num [six,eleven] at bound
    omega
  have ceiling := (circumferenceSum%) G 13 12 noLong (by decide) small block
  omega

def cap (n : Nat) : Nat := max (((n-1)*(n-1))/4+1) (6*(n-1))

theorem paid {n : Nat} (G : Graph n) (lower : 13≤n) (upper : n≤49)
    (odd : ¬(relation G).Bipartite) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCount≤cap n := by
  by_contra! tooDense
  have left : (n-1)*(n-1)/4+1<G.edgeCount :=
    (le_max_left _ _).trans_lt tooDense
  have right : 6*(n-1)<G.edgeCount := (le_max_right _ _).trans_lt tooDense
  have density : (n-1)*(n-1)+4<4*G.edgeCount := by omega
  have real : 6*(n-1)<(relation G).edgeCount := by rwa [edge_count]
  obtain ⟨k,large,v,distinct,edges⟩ := long_cycle (relation G) real
  exact avoid (C13BrandtOutsideDegree.exact C13HamiltonianTarget.exact G lower upper odd density
    ⟨k,large,(C12RimSplice.exact_iff G).mp ⟨v,distinct,edges⟩⟩)

#print axioms paid
end Erdos556External.C13CliqueSevenNonBipartite
