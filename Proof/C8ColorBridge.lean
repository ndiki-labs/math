module
import all Erdos556External.DominantColourDensity
import all Erdos556External.ExteriorBlockReduction
import all Erdos556.RamseyBridge

/-! Christian Hissibini, private candidate. The two small even cases
need only the stated one-colour upper bounds. The declarations below
consume those bounds on the actual colour graphs. -/
namespace Erdos556External.SmallEvenExtremalRamsey

open Erdos556 RamseyC9
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

theorem from_edge_cap {n N cap : Nat} (strict : 6*cap<N*(N-1))
    (upper : ∀ G : Graph N, (¬ContainsExact G n) → G.edgeCount≤cap) :
    RamseyProperty n N := by
  intro colour symmetric
  apply Classical.byContradiction
  intro absent
  let G (c : Fin 3) := colourGraph colour symmetric c
  have bounded (c : Fin 3) : (G c).edgeCount≤cap := by
    apply upper
    rintro ⟨vertices, injective, rim⟩
    exact absent ⟨vertices,injective,c,fun i => (rim i).2⟩
  have partition := DominantColourDensity.actual_edge_partition colour symmetric
  change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=N*(N-1) at partition
  have zero := bounded 0
  have one := bounded 1
  have last := bounded 2
  omega

theorem ramsey8
    (upper : ∀ G : Graph 29, (¬ContainsExact G 8) → G.edgeCount≤135) :
    RamseyProperty 8 (4*8-3) := from_edge_cap (by decide) upper

theorem ramsey10
    (upper : ∀ G : Graph 27, (¬ContainsExact G 10) → G.edgeCount≤116) :
    RamseyProperty 10 (4*10-3) :=
  ramseyProperty_mono (by decide : 27≤4*10-3) (from_edge_cap (by decide) upper)

#print axioms from_edge_cap
#print axioms ramsey8
#print axioms ramsey10

end Erdos556External.SmallEvenExtremalRamsey
