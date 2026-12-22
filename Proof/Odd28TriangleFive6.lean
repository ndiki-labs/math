module
import all Odd28TriangleFiveProfiles6
import all Odd28TrianglePlan6
import all Odd28TriangleDouble6

namespace Erdos556External.Odd28TriangleFive6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd28TrianglePlan6
open Odd28TriangleFiveProfiles6 (score matrix targetFlag)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
universe u

private def plan0 : Two 5 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][s.val]),(fun s=>[.triangle 1 2 7,.detour2 (fun i=>[0,6,2,1,7,3,4,5][i.val]),.triangle 1 4 7,.detour2 (fun i=>[0,6,2,3,4,1,7,5][i.val])][s.val]),(fun s=>[.triangle 1 2 7,.detour1 (fun i=>[0,6,3,2,1,4,5][i.val]),.triangle 1 4 7,.detour1 (fun i=>[0,6,3,2,1,4,5][i.val])][s.val]),(fun s=>[.triangle 1 2 7,.detour2 (fun i=>[0,6,4,1,7,3,2,5][i.val]),.triangle 1 4 7,.detour2 (fun i=>[0,6,4,3,2,1,7,5][i.val])][s.val])][r.val])⟩
private theorem valid0 : plan0.check (matrix (targetFlag 0))=true := by decide +kernel
private theorem roof0 : ∀ h : Fin 3,score (targetFlag 0) h≤16 := by decide +kernel

private def plan1 : Two 5 := ⟨0,(some 1),0,2,(fun r=>[(fun s=>[.triangle 1 2 7,.detour1 (fun i=>[0,4,3,7,1,2,5][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,5][i.val]),.detour1 (fun i=>[0,4,3,2,1,7,5][i.val])][s.val]),(fun s=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][s.val]),(fun s=>[.triangle 1 2 7,.detour1 (fun i=>[0,4,3,7,1,2,5][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,5][i.val]),.detour1 (fun i=>[0,4,3,2,1,7,5][i.val])][s.val]),(fun s=>[.triangle 1 2 7,.detour1 (fun i=>[0,4,3,7,1,2,5][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,5][i.val]),.detour1 (fun i=>[0,4,3,2,1,7,5][i.val])][s.val])][r.val])⟩
private theorem valid1 : plan1.check (matrix (targetFlag 1))=true := by decide +kernel
private theorem roof1 : ∀ h : Fin 3,score (targetFlag 1) h≤16 := by decide +kernel

private def plan2 : Two 5 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][s.val]),(fun s=>[.triangle 1 2 7,.detour2 (fun i=>[0,6,2,1,7,3,4,5][i.val]),.detour1 (fun i=>[0,3,2,1,7,4,5][i.val]),.triangle 1 5 7][s.val]),(fun s=>[.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6][s.val]),(fun s=>[.triangle 1 2 7,.detour1 (fun i=>[0,6,4,3,2,1,5][i.val]),.detour1 (fun i=>[0,3,2,1,7,4,5][i.val]),.triangle 1 5 7][s.val])][r.val])⟩
private theorem valid2 : plan2.check (matrix (targetFlag 2))=true := by decide +kernel
private theorem roof2 : ∀ h : Fin 3,score (targetFlag 2) h≤16 := by decide +kernel

private def plan3 : Two 5 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][s.val]),(fun s=>[.triangle 1 2 7,.detour2 (fun i=>[0,6,2,1,7,3,4,5][i.val]),.triangle 1 4 7,.detour2 (fun i=>[0,6,2,3,4,1,7,5][i.val])][s.val]),(fun s=>[.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6][s.val]),(fun s=>[.triangle 1 2 7,.detour2 (fun i=>[0,6,4,1,7,3,2,5][i.val]),.triangle 1 4 7,.detour2 (fun i=>[0,6,4,3,2,1,7,5][i.val])][s.val])][r.val])⟩
private theorem valid3 : plan3.check (matrix (targetFlag 3))=true := by decide +kernel
private theorem roof3 : ∀ h : Fin 3,score (targetFlag 3) h≤16 := by decide +kernel

private def plan4 : Two 5 := ⟨0,(some 5),1,0,(fun r=>[(fun s=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][s.val]),(fun s=>[.triangle 0 5 7,.detour2 (fun i=>[0,6,2,3,4,1,7,5][i.val]),.detour1 (fun i=>[0,1,4,3,2,7,5][i.val]),.detour2 (fun i=>[0,6,2,1,4,3,7,5][i.val])][s.val]),(fun s=>[.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6][s.val]),(fun s=>[.triangle 0 5 7,.detour2 (fun i=>[0,6,4,3,2,1,7,5][i.val]),.detour1 (fun i=>[0,1,4,3,2,7,5][i.val]),.detour2 (fun i=>[0,6,4,1,2,3,7,5][i.val])][s.val])][r.val])⟩
private theorem valid4 : plan4.check (matrix (targetFlag 4))=true := by decide +kernel
private theorem roof4 : ∀ h : Fin 3,score (targetFlag 4) h≤16 := by decide +kernel

private def plan5 : Two 5 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][s.val]),(fun s=>[.triangle 1 2 7,.detour2 (fun i=>[0,6,2,1,7,3,4,5][i.val]),.triangle 1 4 7,.detour2 (fun i=>[0,6,2,3,4,1,7,5][i.val])][s.val]),(fun s=>[.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6,.triangle 0 3 6][s.val]),(fun s=>[.triangle 1 2 7,.detour2 (fun i=>[0,6,4,1,7,3,2,5][i.val]),.triangle 1 4 7,.detour2 (fun i=>[0,6,4,3,2,1,7,5][i.val])][s.val])][r.val])⟩
private theorem valid5 : plan5.check (matrix (targetFlag 5))=true := by decide +kernel
private theorem roof5 : ∀ h : Fin 3,score (targetFlag 5) h≤16 := by decide +kernel

private def plan6 : Three 5 := ⟨0,1,4,1,2,0,(fun r=>[(fun s=>[(fun t=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][t.val]),(fun t=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][t.val]),(fun t=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][t.val]),(fun t=>[.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6,.triangle 0 1 6][t.val])][s.val]),(fun s=>[(fun t=>[.triangle 0 4 8,.triangle 1 2 7,.triangle 1 2 7,.triangle 1 2 7][t.val]),(fun t=>[.triangle 0 4 8,.detour2 (fun i=>[0,6,2,1,7,3,4,5][i.val]),.detour2 (fun i=>[0,1,7,3,2,8,4,5][i.val]),.triangle 3 4 8][t.val]),(fun t=>[.triangle 0 4 8,.detour1 (fun i=>[0,6,2,1,7,4,5][i.val]),.detour1 (fun i=>[0,6,2,1,7,4,5][i.val]),.triangle 3 4 8][t.val]),(fun t=>[.triangle 0 4 8,.triangle 1 5 7,.triangle 1 5 7,.triangle 1 5 7][t.val])][s.val]),(fun s=>[(fun t=>[.triangle 0 4 8,.triangle 1 2 7,.triangle 1 2 7,.triangle 1 2 7][t.val]),(fun t=>[.triangle 0 4 8,.detour2 (fun i=>[0,6,3,2,1,8,4,5][i.val]),.detour2 (fun i=>[0,1,7,3,2,8,4,5][i.val]),.triangle 3 4 8][t.val]),(fun t=>[.triangle 0 4 8,.detour2 (fun i=>[0,6,3,2,1,7,4,5][i.val]),.detour2 (fun i=>[0,6,3,2,1,7,4,5][i.val]),.triangle 3 4 8][t.val]),(fun t=>[.triangle 0 4 8,.triangle 1 5 7,.triangle 1 5 7,.triangle 1 5 7][t.val])][s.val]),(fun s=>[(fun t=>[.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6][t.val]),(fun t=>[.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6][t.val]),(fun t=>[.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6][t.val]),(fun t=>[.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6,.triangle 0 4 6][t.val])][s.val])][r.val])⟩
private theorem valid6 : plan6.check (matrix (targetFlag 6))=true := by decide +kernel
private theorem roof6 : ∀ h : Fin 3,score (targetFlag 6) h≤16 := by decide +kernel

private def plan7 : Two 5 := ⟨1,(some 4),2,0,(fun r=>[(fun s=>[.triangle 1 2 6,.triangle 1 2 6,.triangle 1 2 6,.triangle 1 2 6][s.val]),(fun s=>[.detour2 (fun i=>[0,7,4,3,6,1,2,5][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,5][i.val]),.detour2 (fun i=>[0,1,6,3,2,7,4,5][i.val]),.triangle 3 4 7][s.val]),(fun s=>[.detour1 (fun i=>[0,1,6,4,3,2,5][i.val]),.detour1 (fun i=>[0,1,6,4,3,2,5][i.val]),.detour1 (fun i=>[0,1,6,4,3,2,5][i.val]),.triangle 3 4 7][s.val]),(fun s=>[.detour2 (fun i=>[0,7,4,3,2,1,6,5][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,5][i.val]),.detour2 (fun i=>[0,3,4,7,2,1,6,5][i.val]),.triangle 3 4 7][s.val])][r.val])⟩
private theorem valid7 : plan7.check (matrix (targetFlag 7))=true := by decide +kernel
private theorem roof7 : ∀ h : Fin 3,score (targetFlag 7) h≤16 := by decide +kernel

private def plan8 : Two 5 := ⟨1,(some 4),2,0,(fun r=>[(fun s=>[.triangle 1 2 6,.triangle 1 2 6,.triangle 1 2 6,.triangle 1 2 6][s.val]),(fun s=>[.detour2 (fun i=>[0,7,4,3,6,1,2,5][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,5][i.val]),.detour2 (fun i=>[0,1,6,3,2,7,4,5][i.val]),.triangle 3 4 7][s.val]),(fun s=>[.detour1 (fun i=>[0,1,6,4,3,2,5][i.val]),.detour1 (fun i=>[0,1,6,4,3,2,5][i.val]),.detour1 (fun i=>[0,1,6,4,3,2,5][i.val]),.triangle 3 4 7][s.val]),(fun s=>[.detour2 (fun i=>[0,7,4,3,2,1,6,5][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,5][i.val]),.detour2 (fun i=>[0,3,4,7,2,1,6,5][i.val]),.triangle 3 4 7][s.val])][r.val])⟩
private theorem valid8 : plan8.check (matrix (targetFlag 8))=true := by decide +kernel
private theorem roof8 : ∀ h : Fin 3,score (targetFlag 8) h≤16 := by decide +kernel

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+6≤4*δ) (pathLong : 8≤p) (stock : p+33≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  have none h (fit : h+3≤5) :
      ¬Nonempty (FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : ThreeSegmentFan.Exterior P Q apart)=>
          G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2) := by
    rintro ⟨fan⟩
    exact Odd28TriangleDouble6.reject_fan G P Q apart minimum margin pathLong stock free standard detour
      (by decide) ⟨h,by omega⟩ fan
  obtain ⟨mode,lo,actual,covered⟩ := Odd28TriangleFiveProfiles6.profile G P Q apart minimum margin pathLong free standard detour none
  have finish (roof : ∀ h : Fin 3,score (targetFlag mode) h≤16) :
      Recruit G P Q apart :=
    Odd28TrianglePlan6.recruit G P Q apart minimum stock (by decide)
      free standard (score (targetFlag mode)) roof covered
  have options : mode=0 ∨ mode=1 ∨ mode=2 ∨ mode=3 ∨ mode=4 ∨ mode=5 ∨ mode=6 ∨ mode=7 ∨ mode=8 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Two.execute G P Q apart free detour (finish roof0) _ (fun i j=>(actual i j).mp) plan0 valid0
  · exact Two.execute G P Q apart free detour (finish roof1) _ (fun i j=>(actual i j).mp) plan1 valid1
  · exact Two.execute G P Q apart free detour (finish roof2) _ (fun i j=>(actual i j).mp) plan2 valid2
  · exact Two.execute G P Q apart free detour (finish roof3) _ (fun i j=>(actual i j).mp) plan3 valid3
  · exact Two.execute G P Q apart free detour (finish roof4) _ (fun i j=>(actual i j).mp) plan4 valid4
  · exact Two.execute G P Q apart free detour (finish roof5) _ (fun i j=>(actual i j).mp) plan5 valid5
  · exact Three.execute G P Q apart free detour (finish roof6) _ (fun i j=>(actual i j).mp) plan6 valid6
  · exact Two.execute G P Q apart free detour (finish roof7) _ (fun i j=>(actual i j).mp) plan7 valid7
  · exact Two.execute G P Q apart free detour (finish roof8) _ (fun i j=>(actual i j).mp) plan8 valid8

#print axioms extend
end Erdos556External.Odd28TriangleFive6
