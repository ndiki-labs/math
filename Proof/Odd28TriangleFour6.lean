module
import all Odd28TriangleFourProfiles6
import all Odd28TrianglePlan6
import all Odd28TriangleDouble6

namespace Erdos556External.Odd28TriangleFour6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd28TrianglePlan6
open Odd28TriangleFourProfiles6 (score matrix targetFlag)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
universe u

private def plan0 : Two 4 := ⟨0,none,1,0,(fun r=>[(fun s=>[.triangle 0 1 5,.triangle 0 1 5,.triangle 0 1 5,.triangle 0 1 5][s.val]),(fun s=>[.triangle 0 5 6,.detour2 (fun i=>[0,1,6,5,2,3,4][i.val]),.triangle 2 5 6,.detour2 (fun i=>[0,1,2,5,6,3,4][i.val])][s.val]),(fun s=>[.triangle 0 5 6,.detour1 (fun i=>[0,1,6,5,3,4][i.val]),.detour2 (fun i=>[0,1,2,6,5,3,4][i.val]),.triangle 3 5 6][s.val]),(fun s=>[.triangle 0 4 5,.triangle 0 4 5,.triangle 0 4 5,.triangle 0 4 5][s.val])][r.val])⟩
private theorem valid0 : plan0.check (matrix (targetFlag 0))=true := by decide +kernel
private theorem roof0 : ∀ h : Fin 2,score (targetFlag 0) h≤16 := by decide +kernel

private def plan1 : Two 4 := ⟨0,none,1,0,(fun r=>[(fun s=>[.triangle 0 1 5,.triangle 0 1 5,.triangle 0 1 5,.triangle 0 1 5][s.val]),(fun s=>[.triangle 0 5 6,.detour2 (fun i=>[0,1,6,5,2,3,4][i.val]),.triangle 2 5 6,.detour2 (fun i=>[0,1,2,5,6,3,4][i.val])][s.val]),(fun s=>[.triangle 0 3 5,.triangle 0 3 5,.triangle 0 3 5,.triangle 0 3 5][s.val]),(fun s=>[.triangle 0 5 6,.detour2 (fun i=>[0,3,2,1,6,5,4][i.val]),.detour1 (fun i=>[0,1,2,6,5,4][i.val]),.detour2 (fun i=>[0,1,2,3,6,5,4][i.val])][s.val])][r.val])⟩
private theorem valid1 : plan1.check (matrix (targetFlag 1))=true := by decide +kernel
private theorem roof1 : ∀ h : Fin 2,score (targetFlag 1) h≤16 := by decide +kernel

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+6≤4*δ) (pathLong : 8≤p) (stock : p+33≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  have none h (fit : h+3≤4) :
      ¬Nonempty (FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : ThreeSegmentFan.Exterior P Q apart)=>
          G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2) := by
    rintro ⟨fan⟩
    exact Odd28TriangleDouble6.reject_fan G P Q apart minimum margin pathLong stock free standard detour
      (by decide) ⟨h,by omega⟩ fan
  obtain ⟨mode,lo,actual,covered⟩ := Odd28TriangleFourProfiles6.profile G P Q apart minimum margin pathLong free standard detour none
  have finish (roof : ∀ h : Fin 2,score (targetFlag mode) h≤16) :
      Recruit G P Q apart :=
    Odd28TrianglePlan6.recruit G P Q apart minimum stock (by decide)
      free standard (score (targetFlag mode)) roof covered
  have options : mode=0 ∨ mode=1 := by omega
  rcases options with rfl|rfl
  · exact Two.execute G P Q apart free detour (finish roof0) _ (fun i j=>(actual i j).mp) plan0 valid0
  · exact Two.execute G P Q apart free detour (finish roof1) _ (fun i j=>(actual i j).mp) plan1 valid1

#print axioms extend
end Erdos556External.Odd28TriangleFour6
