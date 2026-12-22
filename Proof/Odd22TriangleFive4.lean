module
public meta import Lean.PrivateName
import all Odd28TriangleFive6
import all Odd22TriangleFiveProfiles4
import all Odd28TrianglePlan6
import all Odd22TriangleDouble4

namespace Erdos556External.Odd22TriangleFive4
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd28TrianglePlan6
open Odd22TriangleFiveProfiles4 (score matrix targetFlag)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
universe u

macro "oldTrianglePlan%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd28TriangleFive6 name.getId))

private abbrev plan0 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan0
private theorem valid0 : plan0.check (matrix (targetFlag 0))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid0
private theorem roof0 : ∀ h : Fin 3,score (targetFlag 0) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof0

private abbrev plan1 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan1
private theorem valid1 : plan1.check (matrix (targetFlag 1))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid1
private theorem roof1 : ∀ h : Fin 3,score (targetFlag 1) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof1

private abbrev plan2 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan2
private theorem valid2 : plan2.check (matrix (targetFlag 2))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid2
private theorem roof2 : ∀ h : Fin 3,score (targetFlag 2) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof2

private abbrev plan3 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan3
private theorem valid3 : plan3.check (matrix (targetFlag 3))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid3
private theorem roof3 : ∀ h : Fin 3,score (targetFlag 3) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof3

private abbrev plan4 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan4
private theorem valid4 : plan4.check (matrix (targetFlag 4))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid4
private theorem roof4 : ∀ h : Fin 3,score (targetFlag 4) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof4

private abbrev plan5 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan5
private theorem valid5 : plan5.check (matrix (targetFlag 5))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid5
private theorem roof5 : ∀ h : Fin 3,score (targetFlag 5) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof5

private abbrev plan6 : Three 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan6
private theorem valid6 : plan6.check (matrix (targetFlag 6))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid6
private theorem roof6 : ∀ h : Fin 3,score (targetFlag 6) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof6

private abbrev plan7 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan7
private theorem valid7 : plan7.check (matrix (targetFlag 7))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid7
private theorem roof7 : ∀ h : Fin 3,score (targetFlag 7) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof7

private abbrev plan8 : Two 5 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.plan8
private theorem valid8 : plan8.check (matrix (targetFlag 8))=true := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.valid8
private theorem roof8 : ∀ h : Fin 3,score (targetFlag 8) h≤16 := oldTrianglePlan% Erdos556External.Odd28TriangleFive6.roof8

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+4≤4*δ) (pathLong : 11≤p) (stock : p+33≤2*δ)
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
    exact Odd22TriangleDouble4.reject_fan G P Q apart minimum margin (by omega) stock free standard detour
      (by decide) ⟨h,by omega⟩ fan
  obtain ⟨mode,lo,actual,covered⟩ := Odd22TriangleFiveProfiles4.profile G P Q apart minimum margin pathLong free standard detour none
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
end Erdos556External.Odd22TriangleFive4
