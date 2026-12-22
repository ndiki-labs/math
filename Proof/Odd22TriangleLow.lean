module
import all Odd22TriangleBook
import all Odd22TriangleShortConnectivity4

namespace Erdos556External.Odd22TriangleLow
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd22TriangleAdvance
set_option autoImplicit false
set_option maxRecDepth 32768

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+4≤4*δ →
    37≤δ → 11≤p → p≤41 → p+33≤2*δ →
    (∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
    (∀ a b,P.vertex a≠Q.vertex b) →
    (∀ r,7≤r → r+2≤span→∀ R : Path G.Adj (r+1),
       (∀ i j,P.vertex i≠R.vertex j) → Extends P ∨ OutsideExtension P R) →
    ∀ i j : Fin (p+1),i.val+8≤j.val → j.val ≤ i.val+span →
    G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) →
    G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) → Extends P

private def mode : Mode := ⟨21,37,4⟩

private def geometry (p : Nat) : Prop :=
  6≤hits mode p ∧ 8≤span mode p ∧
    EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
    p+5≤4*(mode.stock-hits mode p)

private instance (p : Nat) : Decidable (geometry p) := by unfold geometry;infer_instance

private theorem paths (p : Nat) (lower : 11≤p) (upper : p≤41) :
    geometry p ∧ ((List.range (span mode p-8)).all (fun i=>cell mode p (7+i)))=true := by
  have tested : ∀ i : Fin 42,11 ≤ i.val →
      geometry i.val ∧ ((List.range (span mode i.val-8)).all (fun j=>cell mode i.val (7+j)))=true := by
    decide +kernel
  exact tested ⟨p,by omega⟩ lower

theorem weak (closer : Closer) : Odd22TriangleBook.Weak := by
  intro V _ p δ G stock dense ambient minimum connected free P small large
  by_cases short : p≤10
  · exact Odd22TriangleShortConnectivity4.extend (margin:=4) G minimum stock (by decide) dense
      (by omega) connected P small (by omega)
  obtain ⟨geometry,cells⟩ := paths p (by omega) large
  refine through_route G mode (by decide) stock dense ambient minimum connected free P small large
    geometry cells ?_
  intro q qLong Q apart longer i j far near enter leave
  exact closer G minimum dense stock (by omega) large (by omega) free qLong P Q apart
    longer i j far near enter leave

#print axioms weak
end Erdos556External.Odd22TriangleLow
