module
import all C13RimExterior

/-! Christian Hissibini, private. Join an actual labelled exterior
path to a prescribed arc of an odd rim. The cycle is always simple. -/
namespace Erdos556External.C13ExteriorRimSplice

open RamseyC12 C12RostaFrame C12RostaRed C12RimSplice C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

theorem along_exterior {n k d l : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (fit : d<k) (a : Fin k) {x y : Fin (n-k)}
    (path : (relation E.graph).SimplePath l x y)
    (join : cycleStep a d∈touches r (E.label x))
    (close : a∈touches r (E.label y)) : G.ContainsCycle (d+1+l+1) := by
  let H := relation G
  have actual (i : Fin k) : H.Adj (r.vertices i) (r.vertices (cycleStep i 1)) := r.follows _ _ rfl
  let rimPath := H.path_along_cycle (l:=d) r.vertices r.vertices.injective actual a fit
  let lead :=  rimPath.snoc (E.label x) (fun i=>E.fresh x _)
    ((touches_iff r _ _).mp join)
  let exteriorPath : H.SimplePath l (E.label x) (E.label y) :=
    RamseyC9.Graph.SimplePath.liftInduced E.label E.label.injective path
  have apart (i : Fin (d+1+1)) (j : Fin (l+1))
      (eq : lead.vertex i=exteriorPath.vertex j) : lead.vertex i=E.label x := by
    induction i using Fin.lastCases with
    | last => exact lead.last
    | cast i =>
      have same : rimPath.vertex i=E.label (path.vertex j) := by
        simpa [lead,exteriorPath,RamseyC9.Graph.SimplePath.snoc,
          RamseyC9.Graph.SimplePath.liftInduced] using eq
      exact (E.fresh (path.vertex j) _ same).elim
  let combined := lead.join exteriorPath apart
  have closing : H.Adj (E.label y) (r.vertices a) := H.symmetric ((touches_iff r _ _).mp close)
  exact (exact_iff G).mp ⟨combined.vertex,combined.injective,H.cycle_embedding_of_closed_path combined closing⟩

#print axioms along_exterior

end Erdos556External.C13ExteriorRimSplice
