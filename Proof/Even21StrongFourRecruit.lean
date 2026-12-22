module
public meta import Lean.PrivateName
import all Even21StrongFiveLineCharge
import all Odd35FourLift

namespace Erdos556External.Even21StrongFourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence Odd35FourLift
open scoped Classical
set_option autoImplicit false
universe u

macro "vanishingFour34Fact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

def Shared {V : Type u} {p : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    {Q : Path G.Adj 5} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (i j : Fin 5) (b c : Exterior P Q apart) : Prop :=
  b≠c ∧ G.Adj (Q.vertex i) b.val.val ∧ G.Adj (Q.vertex j) b.val.val ∧
    G.Adj (Q.vertex i) c.val.val ∧ G.Adj (Q.vertex j) c.val.val

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (stock : 32≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin 5,i.val+1<j.val ∧ ∃ b c : Exterior P Q apart,Shared i j b c := by
  classical
  by_contra absent
  apply Even21StrongFiveLineCharge.impossible G minimum margin (by omega) (by decide : 4≤6) P Q apart standard id
    (fun _ _ same=>same)
  intro i j ordered b c bi bj ci cj
  change i.val<j.val at ordered
  by_contra different
  by_cases gap : i.val+1<j.val
  · exact absent ⟨i,j,gap,b,c,different,bi,bj,ci,cj⟩
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
    (liftOutside P Q apart) b.val b.property i j (by omega) bi.symm bj.symm)

#print axioms recruit
end Erdos556External.Even21StrongFourRecruit
