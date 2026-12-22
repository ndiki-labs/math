module
import all Odd28TriangleSixProfiles6
import all Odd28TrianglePlan6
import all Odd28TriangleDouble6

namespace Erdos556External.Odd28TriangleSix6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd28TrianglePlan6
open Odd28TriangleSixProfiles6 (score matrix targetFlag)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
universe u

private def plan0 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,4,5,2,1,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,7,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid0 : plan0.check (matrix (targetFlag 0))=true := by decide +kernel
private theorem roof0 : ∀ h : Fin 4,score (targetFlag 0) h≤16 := by decide +kernel

private def plan1 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid1 : plan1.check (matrix (targetFlag 1))=true := by decide +kernel
private theorem roof1 : ∀ h : Fin 4,score (targetFlag 1) h≤16 := by decide +kernel

private def plan2 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,7,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,4,5,1,2,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,4,3,2,1,5,6][i.val]),.detour1 (fun i=>[0,7,4,3,2,1,5,6][i.val]),.triangle 1 5 8][s.val])][r.val])⟩
private theorem valid2 : plan2.check (matrix (targetFlag 2))=true := by decide +kernel
private theorem roof2 : ∀ h : Fin 4,score (targetFlag 2) h≤16 := by decide +kernel

private def plan3 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid3 : plan3.check (matrix (targetFlag 3))=true := by decide +kernel
private theorem roof3 : ∀ h : Fin 4,score (targetFlag 3) h≤16 := by decide +kernel

private def plan4 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,4,5,2,1,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,7,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid4 : plan4.check (matrix (targetFlag 4))=true := by decide +kernel
private theorem roof4 : ∀ h : Fin 4,score (targetFlag 4) h≤16 := by decide +kernel

private def plan5 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid5 : plan5.check (matrix (targetFlag 5))=true := by decide +kernel
private theorem roof5 : ∀ h : Fin 4,score (targetFlag 5) h≤16 := by decide +kernel

private def plan6 : Two 6 := ⟨0,(some 5),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,2,1,4,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 5 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,4,1,2,3,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid6 : plan6.check (matrix (targetFlag 6))=true := by decide +kernel
private theorem roof6 : ∀ h : Fin 4,score (targetFlag 6) h≤16 := by decide +kernel

private def plan7 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,3,4,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid7 : plan7.check (matrix (targetFlag 7))=true := by decide +kernel
private theorem roof7 : ∀ h : Fin 4,score (targetFlag 7) h≤16 := by decide +kernel

private def plan8 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,7,3,2,1,4,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid8 : plan8.check (matrix (targetFlag 8))=true := by decide +kernel
private theorem roof8 : ∀ h : Fin 4,score (targetFlag 8) h≤16 := by decide +kernel

private def plan9 : Two 6 := ⟨0,(some 1),0,2,(fun r=>[(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid9 : plan9.check (matrix (targetFlag 9))=true := by decide +kernel
private theorem roof9 : ∀ h : Fin 4,score (targetFlag 9) h≤16 := by decide +kernel

private def plan10 : Two 6 := ⟨0,(some 1),0,2,(fun r=>[(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid10 : plan10.check (matrix (targetFlag 10))=true := by decide +kernel
private theorem roof10 : ∀ h : Fin 4,score (targetFlag 10) h≤16 := by decide +kernel

private def plan11 : Two 6 := ⟨0,(some 4),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 4 8,.detour1 (fun i=>[0,7,2,1,5,4,3,6][i.val]),.detour1 (fun i=>[0,1,5,4,8,2,3,6][i.val]),.triangle 3 4 8][s.val]),(fun s=>[.triangle 0 4 8,.detour2 (fun i=>[0,7,3,2,1,8,4,5,6][i.val]),.detour1 (fun i=>[0,1,5,4,8,2,3,6][i.val]),.triangle 3 4 8][s.val]),(fun s=>[.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7][s.val])][r.val])⟩
private theorem valid11 : plan11.check (matrix (targetFlag 11))=true := by decide +kernel
private theorem roof11 : ∀ h : Fin 4,score (targetFlag 11) h≤16 := by decide +kernel

private def plan12 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,5,1,8,3,2,6][i.val]),.detour1 (fun i=>[0,7,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,5,1,8,3,2,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7][s.val])][r.val])⟩
private theorem valid12 : plan12.check (matrix (targetFlag 12))=true := by decide +kernel
private theorem roof12 : ∀ h : Fin 4,score (targetFlag 12) h≤16 := by decide +kernel

private def plan13 : Two 6 := ⟨0,(some 1),0,2,(fun r=>[(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour1 (fun i=>[0,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid13 : plan13.check (matrix (targetFlag 13))=true := by decide +kernel
private theorem roof13 : ∀ h : Fin 4,score (targetFlag 13) h≤16 := by decide +kernel

private def plan14 : Two 6 := ⟨0,(some 6),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 6 8,.detour2 (fun i=>[0,7,2,3,4,5,1,8,6][i.val]),.detour1 (fun i=>[0,1,5,4,3,2,8,6][i.val]),.detour1 (fun i=>[0,4,5,1,2,3,8,6][i.val])][s.val]),(fun s=>[.triangle 0 6 8,.detour1 (fun i=>[0,7,3,4,5,1,8,6][i.val]),.detour1 (fun i=>[0,1,5,4,3,2,8,6][i.val]),.detour1 (fun i=>[0,4,5,1,2,3,8,6][i.val])][s.val]),(fun s=>[.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7][s.val])][r.val])⟩
private theorem valid14 : plan14.check (matrix (targetFlag 14))=true := by decide +kernel
private theorem roof14 : ∀ h : Fin 4,score (targetFlag 14) h≤16 := by decide +kernel

private def plan15 : Two 6 := ⟨0,(some 4),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 4 8,.detour1 (fun i=>[0,7,2,1,5,4,3,6][i.val]),.detour1 (fun i=>[0,1,5,4,8,2,3,6][i.val]),.triangle 3 4 8][s.val]),(fun s=>[.triangle 0 4 8,.detour2 (fun i=>[0,7,3,2,1,8,4,5,6][i.val]),.detour1 (fun i=>[0,1,5,4,8,2,3,6][i.val]),.triangle 3 4 8][s.val]),(fun s=>[.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7][s.val])][r.val])⟩
private theorem valid15 : plan15.check (matrix (targetFlag 15))=true := by decide +kernel
private theorem roof15 : ∀ h : Fin 4,score (targetFlag 15) h≤16 := by decide +kernel

private def plan16 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,5,1,8,3,2,6][i.val]),.detour1 (fun i=>[0,7,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,4,5,1,8,3,2,6][i.val]),.detour2 (fun i=>[0,7,3,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7,.triangle 0 4 7][s.val])][r.val])⟩
private theorem valid16 : plan16.check (matrix (targetFlag 16))=true := by decide +kernel
private theorem roof16 : ∀ h : Fin 4,score (targetFlag 16) h≤16 := by decide +kernel

private def plan17 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid17 : plan17.check (matrix (targetFlag 17))=true := by decide +kernel
private theorem roof17 : ∀ h : Fin 4,score (targetFlag 17) h≤16 := by decide +kernel

private def plan18 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid18 : plan18.check (matrix (targetFlag 18))=true := by decide +kernel
private theorem roof18 : ∀ h : Fin 4,score (targetFlag 18) h≤16 := by decide +kernel

private def plan19 : Two 6 := ⟨0,(some 1),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 1 8,.detour1 (fun i=>[0,7,2,1,5,4,3,6][i.val]),.triangle 1 2 8,.detour1 (fun i=>[0,7,2,1,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 1 8,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 0 1 8,.detour1 (fun i=>[0,7,4,3,2,1,5,6][i.val]),.triangle 1 2 8,.detour1 (fun i=>[0,7,4,3,2,1,5,6][i.val])][s.val])][r.val])⟩
private theorem valid19 : plan19.check (matrix (targetFlag 19))=true := by decide +kernel
private theorem roof19 : ∀ h : Fin 4,score (targetFlag 19) h≤16 := by decide +kernel

private def plan20 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,3,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,4,3,2,1,5,6][i.val]),.detour1 (fun i=>[0,3,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val])][r.val])⟩
private theorem valid20 : plan20.check (matrix (targetFlag 20))=true := by decide +kernel
private theorem roof20 : ∀ h : Fin 4,score (targetFlag 20) h≤16 := by decide +kernel

private def plan21 : Two 6 := ⟨4,(some 5),0,0,(fun r=>[(fun s=>[.detour1 (fun i=>[0,8,5,4,1,2,3,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,4,1,2,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 4 7,.triangle 1 4 7,.triangle 1 4 7,.triangle 1 4 7][s.val]),(fun s=>[.detour1 (fun i=>[0,8,5,4,1,2,3,6][i.val]),.detour2 (fun i=>[0,1,8,5,4,7,2,3,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 3 4 7,.triangle 3 4 7,.triangle 3 4 7,.triangle 3 4 7][s.val])][r.val])⟩
private theorem valid21 : plan21.check (matrix (targetFlag 21))=true := by decide +kernel
private theorem roof21 : ∀ h : Fin 4,score (targetFlag 21) h≤16 := by decide +kernel

private def plan22 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,4,1,8,3,2,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val])][s.val])][r.val])⟩
private theorem valid22 : plan22.check (matrix (targetFlag 22))=true := by decide +kernel
private theorem roof22 : ∀ h : Fin 4,score (targetFlag 22) h≤16 := by decide +kernel

private def plan23 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid23 : plan23.check (matrix (targetFlag 23))=true := by decide +kernel
private theorem roof23 : ∀ h : Fin 4,score (targetFlag 23) h≤16 := by decide +kernel

private def plan24 : Two 6 := ⟨4,(some 5),0,0,(fun r=>[(fun s=>[.detour1 (fun i=>[0,8,5,4,1,2,3,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,4,1,2,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 1 4 7,.triangle 1 4 7,.triangle 1 4 7,.triangle 1 4 7][s.val]),(fun s=>[.detour1 (fun i=>[0,8,5,4,1,2,3,6][i.val]),.detour2 (fun i=>[0,1,8,5,4,7,2,3,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,1,2,7,4,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 3 4 7,.triangle 3 4 7,.triangle 3 4 7,.triangle 3 4 7][s.val])][r.val])⟩
private theorem valid24 : plan24.check (matrix (targetFlag 24))=true := by decide +kernel
private theorem roof24 : ∀ h : Fin 4,score (targetFlag 24) h≤16 := by decide +kernel

private def plan25 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,3,4,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid25 : plan25.check (matrix (targetFlag 25))=true := by decide +kernel
private theorem roof25 : ∀ h : Fin 4,score (targetFlag 25) h≤16 := by decide +kernel

private def plan26 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid26 : plan26.check (matrix (targetFlag 26))=true := by decide +kernel
private theorem roof26 : ∀ h : Fin 4,score (targetFlag 26) h≤16 := by decide +kernel

private def plan27 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,3,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,4,3,2,1,5,6][i.val]),.detour1 (fun i=>[0,3,2,1,8,4,5,6][i.val]),.triangle 1 5 8][s.val])][r.val])⟩
private theorem valid27 : plan27.check (matrix (targetFlag 27))=true := by decide +kernel
private theorem roof27 : ∀ h : Fin 4,score (targetFlag 27) h≤16 := by decide +kernel

private def plan28 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,7,4,1,8,3,2,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val])][s.val])][r.val])⟩
private theorem valid28 : plan28.check (matrix (targetFlag 28))=true := by decide +kernel
private theorem roof28 : ∀ h : Fin 4,score (targetFlag 28) h≤16 := by decide +kernel

private def plan29 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,3,4,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid29 : plan29.check (matrix (targetFlag 29))=true := by decide +kernel
private theorem roof29 : ∀ h : Fin 4,score (targetFlag 29) h≤16 := by decide +kernel

private def plan30 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid30 : plan30.check (matrix (targetFlag 30))=true := by decide +kernel
private theorem roof30 : ∀ h : Fin 4,score (targetFlag 30) h≤16 := by decide +kernel

private def plan31 : Two 6 := ⟨1,(some 2),2,3,(fun r=>[(fun s=>[.triangle 1 2 7,.triangle 1 2 7,.triangle 1 2 7,.triangle 1 2 7][s.val]),(fun s=>[.triangle 2 3 8,.detour2 (fun i=>[0,1,7,3,2,8,4,5,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,5,4,3,7,1,2,8,6][i.val])][s.val]),(fun s=>[.triangle 2 3 8,.detour1 (fun i=>[0,1,7,4,8,2,3,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour1 (fun i=>[0,1,7,4,3,2,8,6][i.val])][s.val]),(fun s=>[.triangle 2 3 8,.detour2 (fun i=>[0,1,7,5,4,8,2,3,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,1,7,5,4,3,2,8,6][i.val])][s.val])][r.val])⟩
private theorem valid31 : plan31.check (matrix (targetFlag 31))=true := by decide +kernel
private theorem roof31 : ∀ h : Fin 4,score (targetFlag 31) h≤16 := by decide +kernel

private def plan32 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,2,3,4,5,8,1,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid32 : plan32.check (matrix (targetFlag 32))=true := by decide +kernel
private theorem roof32 : ∀ h : Fin 4,score (targetFlag 32) h≤16 := by decide +kernel

private def plan33 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,3,8,1,2,5,6][i.val]),.detour1 (fun i=>[0,1,8,4,3,2,5,6][i.val]),.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid33 : plan33.check (matrix (targetFlag 33))=true := by decide +kernel
private theorem roof33 : ∀ h : Fin 4,score (targetFlag 33) h≤16 := by decide +kernel

private def plan34 : Two 6 := ⟨0,(some 5),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,2,3,4,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,4,3,2,8,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,4,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,4,3,2,8,5,6][i.val]),.detour2 (fun i=>[0,7,4,1,2,3,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid34 : plan34.check (matrix (targetFlag 34))=true := by decide +kernel
private theorem roof34 : ∀ h : Fin 4,score (targetFlag 34) h≤16 := by decide +kernel

private def plan35 : Two 6 := ⟨0,(some 5),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,2,1,4,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,4,1,2,3,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid35 : plan35.check (matrix (targetFlag 35))=true := by decide +kernel
private theorem roof35 : ∀ h : Fin 4,score (targetFlag 35) h≤16 := by decide +kernel

private def plan36 : Two 6 := ⟨0,(some 1),0,2,(fun r=>[(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,5,4,1,8,3,2,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val])][s.val]),(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour1 (fun i=>[0,5,4,1,8,3,2,6][i.val]),.triangle 1 4 8,.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val])][r.val])⟩
private theorem valid36 : plan36.check (matrix (targetFlag 36))=true := by decide +kernel
private theorem roof36 : ∀ h : Fin 4,score (targetFlag 36) h≤16 := by decide +kernel

private def plan37 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,3,4,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid37 : plan37.check (matrix (targetFlag 37))=true := by decide +kernel
private theorem roof37 : ∀ h : Fin 4,score (targetFlag 37) h≤16 := by decide +kernel

private def plan38 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid38 : plan38.check (matrix (targetFlag 38))=true := by decide +kernel
private theorem roof38 : ∀ h : Fin 4,score (targetFlag 38) h≤16 := by decide +kernel

private def plan39 : Two 6 := ⟨0,(some 5),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,2,3,4,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,4,3,2,8,5,6][i.val]),.detour2 (fun i=>[0,7,2,1,4,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,4,3,2,8,5,6][i.val]),.detour2 (fun i=>[0,7,4,1,2,3,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid39 : plan39.check (matrix (targetFlag 39))=true := by decide +kernel
private theorem roof39 : ∀ h : Fin 4,score (targetFlag 39) h≤16 := by decide +kernel

private def plan40 : Two 6 := ⟨0,(some 5),1,0,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,2,1,4,3,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 0 5 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val]),.detour1 (fun i=>[0,1,2,8,5,4,3,6][i.val]),.detour2 (fun i=>[0,7,4,1,2,3,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid40 : plan40.check (matrix (targetFlag 40))=true := by decide +kernel
private theorem roof40 : ∀ h : Fin 4,score (targetFlag 40) h≤16 := by decide +kernel

private def plan41 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,3,4,1,8,5,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,3,2,1,8,5,6][i.val])][s.val])][r.val])⟩
private theorem valid41 : plan41.check (matrix (targetFlag 41))=true := by decide +kernel
private theorem roof41 : ∀ h : Fin 4,score (targetFlag 41) h≤16 := by decide +kernel

private def plan42 : Two 6 := ⟨0,(some 1),1,2,(fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,2,1,8,3,4,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,2,1,8,5,4,3,6][i.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.triangle 1 2 8,.detour2 (fun i=>[0,7,4,1,8,3,2,5,6][i.val]),.triangle 1 4 8,.detour2 (fun i=>[0,7,4,1,8,5,2,3,6][i.val])][s.val])][r.val])⟩
private theorem valid42 : plan42.check (matrix (targetFlag 42))=true := by decide +kernel
private theorem roof42 : ∀ h : Fin 4,score (targetFlag 42) h≤16 := by decide +kernel

private def plan43 : Two 6 := ⟨1,(some 5),2,0,(fun r=>[(fun s=>[.triangle 1 2 7,.triangle 1 2 7,.triangle 1 2 7,.triangle 1 2 7][s.val]),(fun s=>[.detour2 (fun i=>[0,8,5,4,3,7,1,2,6][i.val]),.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val]),.detour1 (fun i=>[0,1,7,3,2,8,5,6][i.val]),.detour2 (fun i=>[0,4,5,8,3,7,1,2,6][i.val])][s.val]),(fun s=>[.detour1 (fun i=>[0,8,5,4,7,1,2,6][i.val]),.detour1 (fun i=>[0,1,8,5,4,3,2,6][i.val]),.detour2 (fun i=>[0,1,7,4,3,2,8,5,6][i.val]),.detour1 (fun i=>[0,1,7,4,3,8,5,6][i.val])][s.val]),(fun s=>[.detour1 (fun i=>[0,1,7,5,4,3,2,6][i.val]),.detour1 (fun i=>[0,1,7,5,4,3,2,6][i.val]),.detour1 (fun i=>[0,1,7,5,4,3,2,6][i.val]),.detour1 (fun i=>[0,1,7,5,4,3,2,6][i.val])][s.val])][r.val])⟩
private theorem valid43 : plan43.check (matrix (targetFlag 43))=true := by decide +kernel
private theorem roof43 : ∀ h : Fin 4,score (targetFlag 43) h≤16 := by decide +kernel

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+6≤4*δ) (pathLong : 8≤p) (stock : p+33≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  have none h (fit : h+3≤6) :
      ¬Nonempty (FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : ThreeSegmentFan.Exterior P Q apart)=>
          G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2) := by
    rintro ⟨fan⟩
    exact Odd28TriangleDouble6.reject_fan G P Q apart minimum margin pathLong stock free standard detour
      (by decide) ⟨h,by omega⟩ fan
  obtain ⟨mode,lo,actual,covered⟩ := Odd28TriangleSixProfiles6.profile G P Q apart minimum margin pathLong free standard detour none
  have finish (roof : ∀ h : Fin 4,score (targetFlag mode) h≤16) :
      Recruit G P Q apart :=
    Odd28TrianglePlan6.recruit G P Q apart minimum stock (by decide)
      free standard (score (targetFlag mode)) roof covered
  have options : mode=0 ∨ mode=1 ∨ mode=2 ∨ mode=3 ∨ mode=4 ∨ mode=5 ∨ mode=6 ∨ mode=7 ∨ mode=8 ∨ mode=9 ∨ mode=10 ∨ mode=11 ∨ mode=12 ∨ mode=13 ∨ mode=14 ∨ mode=15 ∨ mode=16 ∨ mode=17 ∨ mode=18 ∨ mode=19 ∨ mode=20 ∨ mode=21 ∨ mode=22 ∨ mode=23 ∨ mode=24 ∨ mode=25 ∨ mode=26 ∨ mode=27 ∨ mode=28 ∨ mode=29 ∨ mode=30 ∨ mode=31 ∨ mode=32 ∨ mode=33 ∨ mode=34 ∨ mode=35 ∨ mode=36 ∨ mode=37 ∨ mode=38 ∨ mode=39 ∨ mode=40 ∨ mode=41 ∨ mode=42 ∨ mode=43 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Two.execute G P Q apart free detour (finish roof0) _ (fun i j=>(actual i j).mp) plan0 valid0
  · exact Two.execute G P Q apart free detour (finish roof1) _ (fun i j=>(actual i j).mp) plan1 valid1
  · exact Two.execute G P Q apart free detour (finish roof2) _ (fun i j=>(actual i j).mp) plan2 valid2
  · exact Two.execute G P Q apart free detour (finish roof3) _ (fun i j=>(actual i j).mp) plan3 valid3
  · exact Two.execute G P Q apart free detour (finish roof4) _ (fun i j=>(actual i j).mp) plan4 valid4
  · exact Two.execute G P Q apart free detour (finish roof5) _ (fun i j=>(actual i j).mp) plan5 valid5
  · exact Two.execute G P Q apart free detour (finish roof6) _ (fun i j=>(actual i j).mp) plan6 valid6
  · exact Two.execute G P Q apart free detour (finish roof7) _ (fun i j=>(actual i j).mp) plan7 valid7
  · exact Two.execute G P Q apart free detour (finish roof8) _ (fun i j=>(actual i j).mp) plan8 valid8
  · exact Two.execute G P Q apart free detour (finish roof9) _ (fun i j=>(actual i j).mp) plan9 valid9
  · exact Two.execute G P Q apart free detour (finish roof10) _ (fun i j=>(actual i j).mp) plan10 valid10
  · exact Two.execute G P Q apart free detour (finish roof11) _ (fun i j=>(actual i j).mp) plan11 valid11
  · exact Two.execute G P Q apart free detour (finish roof12) _ (fun i j=>(actual i j).mp) plan12 valid12
  · exact Two.execute G P Q apart free detour (finish roof13) _ (fun i j=>(actual i j).mp) plan13 valid13
  · exact Two.execute G P Q apart free detour (finish roof14) _ (fun i j=>(actual i j).mp) plan14 valid14
  · exact Two.execute G P Q apart free detour (finish roof15) _ (fun i j=>(actual i j).mp) plan15 valid15
  · exact Two.execute G P Q apart free detour (finish roof16) _ (fun i j=>(actual i j).mp) plan16 valid16
  · exact Two.execute G P Q apart free detour (finish roof17) _ (fun i j=>(actual i j).mp) plan17 valid17
  · exact Two.execute G P Q apart free detour (finish roof18) _ (fun i j=>(actual i j).mp) plan18 valid18
  · exact Two.execute G P Q apart free detour (finish roof19) _ (fun i j=>(actual i j).mp) plan19 valid19
  · exact Two.execute G P Q apart free detour (finish roof20) _ (fun i j=>(actual i j).mp) plan20 valid20
  · exact Two.execute G P Q apart free detour (finish roof21) _ (fun i j=>(actual i j).mp) plan21 valid21
  · exact Two.execute G P Q apart free detour (finish roof22) _ (fun i j=>(actual i j).mp) plan22 valid22
  · exact Two.execute G P Q apart free detour (finish roof23) _ (fun i j=>(actual i j).mp) plan23 valid23
  · exact Two.execute G P Q apart free detour (finish roof24) _ (fun i j=>(actual i j).mp) plan24 valid24
  · exact Two.execute G P Q apart free detour (finish roof25) _ (fun i j=>(actual i j).mp) plan25 valid25
  · exact Two.execute G P Q apart free detour (finish roof26) _ (fun i j=>(actual i j).mp) plan26 valid26
  · exact Two.execute G P Q apart free detour (finish roof27) _ (fun i j=>(actual i j).mp) plan27 valid27
  · exact Two.execute G P Q apart free detour (finish roof28) _ (fun i j=>(actual i j).mp) plan28 valid28
  · exact Two.execute G P Q apart free detour (finish roof29) _ (fun i j=>(actual i j).mp) plan29 valid29
  · exact Two.execute G P Q apart free detour (finish roof30) _ (fun i j=>(actual i j).mp) plan30 valid30
  · exact Two.execute G P Q apart free detour (finish roof31) _ (fun i j=>(actual i j).mp) plan31 valid31
  · exact Two.execute G P Q apart free detour (finish roof32) _ (fun i j=>(actual i j).mp) plan32 valid32
  · exact Two.execute G P Q apart free detour (finish roof33) _ (fun i j=>(actual i j).mp) plan33 valid33
  · exact Two.execute G P Q apart free detour (finish roof34) _ (fun i j=>(actual i j).mp) plan34 valid34
  · exact Two.execute G P Q apart free detour (finish roof35) _ (fun i j=>(actual i j).mp) plan35 valid35
  · exact Two.execute G P Q apart free detour (finish roof36) _ (fun i j=>(actual i j).mp) plan36 valid36
  · exact Two.execute G P Q apart free detour (finish roof37) _ (fun i j=>(actual i j).mp) plan37 valid37
  · exact Two.execute G P Q apart free detour (finish roof38) _ (fun i j=>(actual i j).mp) plan38 valid38
  · exact Two.execute G P Q apart free detour (finish roof39) _ (fun i j=>(actual i j).mp) plan39 valid39
  · exact Two.execute G P Q apart free detour (finish roof40) _ (fun i j=>(actual i j).mp) plan40 valid40
  · exact Two.execute G P Q apart free detour (finish roof41) _ (fun i j=>(actual i j).mp) plan41 valid41
  · exact Two.execute G P Q apart free detour (finish roof42) _ (fun i j=>(actual i j).mp) plan42 valid42
  · exact Two.execute G P Q apart free detour (finish roof43) _ (fun i j=>(actual i j).mp) plan43 valid43

#print axioms extend
end Erdos556External.Odd28TriangleSix6
