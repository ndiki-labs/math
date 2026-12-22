module
public meta import Lean.PrivateName
import all Odd28TriangleThree6
import all Odd27TriangleThreeProfiles5
import all Odd28TrianglePlan6
import all Odd27TriangleDouble5

namespace Erdos556External.Odd27TriangleThree5
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd28TrianglePlan6
open Odd27TriangleThreeProfiles5 (score matrix targetFlag)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
universe u

macro "oldTrianglePlan%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd28TriangleThree6 name.getId))

private abbrev plan0 : Two 3 := oldTrianglePlan% Erdos556External.Odd28TriangleThree6.plan0
private theorem valid0 : plan0.check (matrix (targetFlag 0))=true := oldTrianglePlan% Erdos556External.Odd28TriangleThree6.valid0
private theorem roof0 : ∀ h : Fin 1,score (targetFlag 0) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleThree6.roof0

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+5≤4*δ) (pathLong : 11≤p) (stock : p+33≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  have none h (fit : h+3≤3) :
      ¬Nonempty (FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : ThreeSegmentFan.Exterior P Q apart)=>
          G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2) := by
    rintro ⟨fan⟩
    exact Odd27TriangleDouble5.reject_fan G P Q apart minimum margin (by omega) stock free standard detour
      (by decide) ⟨h,by omega⟩ fan
  obtain ⟨mode,lo,actual,covered⟩ := Odd27TriangleThreeProfiles5.profile G P Q apart minimum margin pathLong free standard detour none
  have finish (roof : ∀ h : Fin 1,score (targetFlag mode) h≤16) :
      Recruit G P Q apart :=
    Odd28TrianglePlan6.recruit G P Q apart minimum stock (by decide)
      free standard (score (targetFlag mode)) roof covered
  have same : mode=0 := by omega
  subst mode
  exact Two.execute G P Q apart free detour (finish roof0) _ (fun i j=>(actual i j).mp) plan0 valid0

#print axioms extend
end Erdos556External.Odd27TriangleThree5
