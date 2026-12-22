module
import all C43TriangleAdvance
import all C43TriangleShortConnectivity

namespace Erdos556External.C43TriangleWeak
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd22TriangleAdvance (Mode hits span cell)
set_option autoImplicit false
set_option maxRecDepth 32768

private def mode : Mode := ⟨21,36,4⟩

private def geometry (p : Nat) : Prop :=
  6≤hits mode p ∧ 8≤span mode p ∧
    EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
    p+5≤4*(mode.stock-hits mode p)

private instance (p : Nat) : Decidable (geometry p) := by unfold geometry;infer_instance

private theorem paths (p : Nat) (lower : 11≤p) (upper : p≤39) :
    geometry p ∧ ((List.range (span mode p-8)).all (fun i=>cell mode p (7+i)))=true := by
  have tested : ∀ i : Fin 40,11 ≤ i.val →
      geometry i.val ∧ ((List.range (span mode i.val-8)).all (fun j=>cell mode i.val (7+j)))=true := by
    decide +kernel
  exact tested ⟨p,by omega⟩ lower

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 36≤δ) (dense : Fintype.card V+4≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<21 → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (small : 3≤p) (large : p≤39) : Extends P := by
  by_cases short : p≤10
  · exact C43TriangleShortConnectivity.extend (margin:=4) G minimum stock (by decide) dense
      (by omega) connected P small (by omega)
  obtain ⟨numerical,cells⟩ := paths p (by omega) large
  refine C43TriangleAdvance.through_route G mode (by decide) stock dense ambient minimum connected free P small large
    numerical cells ?_
  intro q qLong Q apart longer i j far near enter leave
  exact C43TriangleClose.close4 G minimum dense stock large (by omega) (by omega) free qLong P Q apart
    longer i j far near enter leave

#print axioms extend
end Erdos556External.C43TriangleWeak
