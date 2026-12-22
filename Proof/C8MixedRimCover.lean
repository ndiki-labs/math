module
import all C8StampedStaticRim

/-! Christian Hissibini, private. Retain a shared cover for the attachment
rows it pays and permit a separate cover in the remaining rows. -/
namespace Erdos556External.C8MixedRimCover
open RamseyC9 ExteriorBlockReduction C8AnchorChord
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

inductive Cell {m : Nat} (rows : List (Row m)) (limit : Nat) where
  | shared (checked : C8StampedStaticRim.Cell rows limit)
  | unique (checked : C8AdaptiveRimCover.Cell m limit)

def profile {m limit : Nat} {rows : List (Row m)} : Cell rows limit → List (Fin m)
  | .shared ordinary => ordinary.profile
  | .unique candidate => candidate.profile

theorem actual {n m k base limit : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 9≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (positive : 1≤k) (attaches : k≤G.neighbourCountOn f x)
    (rows : List (Row m)) (checked : C8RimCover.check rows base)
    (cells : List (Cell rows limit))
    (covers : C8FastRimProfiles.normalized m k⊆cells.map profile) :
    (G.induced f).edgeCount≤limit := by
  obtain ⟨g,inj,edges,off,eq,profile,mem,hits⟩ :=
    C8AnchorProfile.choose_profile G f lo once rim longest avoid x away positive attaches
  rw [←eq]
  obtain ⟨chosen,_,rfl⟩ := List.mem_map.mp (covers (C8FastRimProfiles.covers m k mem))
  cases chosen with
  | shared cell =>
    exact C8StampedStaticRim.cap G g (by omega) inj edges avoid x off rows checked cell hits
  | unique cell =>
    exact C8AdaptiveRimCover.cap G g (by omega) inj edges avoid x off cell hits

#print axioms actual
end Erdos556External.C8MixedRimCover
