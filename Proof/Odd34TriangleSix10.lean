module
import all Odd34TriangleDouble10
import all Odd34TriangleFour10
import all Odd34TriangleSixProfiles10

namespace Erdos556External.Odd34TriangleSix10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd34TriangleOrder10 (labelled)
open Odd34TriangleCertificates10 (Edge Certificate augment)
open Odd34TriangleMask10 (labelQ)
open Odd34TriangleSixProfiles10 (slot matrix targetFlag score)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
universe u

private structure Plan where
  left : Fin 7
  right : Fin 7
  nearLeft : Fin 4
  nearRight : Fin 4
  routes : Fin 4→Fin 4→Certificate 6 9

private def plan : Nat→Plan
  | 0 => ⟨0,1,1,3,fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.detour2 (fun j=>[0,7,2,1,8,3,4,5,6][j.val]),.triangle 1 4 8,.detour2 (fun j=>[0,7,2,1,8,5,4,3,6][j.val]),.triangle 1 6 8][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.detour2 (fun j=>[0,7,4,1,8,3,2,5,6][j.val]),.triangle 1 4 8,.detour2 (fun j=>[0,7,4,1,8,5,2,3,6][j.val]),.triangle 1 6 8][s.val])][r.val]⟩
  | 1 => ⟨0,1,1,3,fun r=>[(fun s=>[.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7,.triangle 0 1 7][s.val]),(fun s=>[.detour2 (fun j=>[0,7,2,1,8,3,4,5,6][j.val]),.triangle 1 4 8,.detour2 (fun j=>[0,7,2,1,8,5,4,3,6][j.val]),.detour1 (fun j=>[0,3,2,5,4,1,8,6][j.val])][s.val]),(fun s=>[.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7,.triangle 0 3 7][s.val]),(fun s=>[.detour2 (fun j=>[0,7,4,1,8,3,2,5,6][j.val]),.triangle 1 4 8,.detour2 (fun j=>[0,7,4,1,8,5,2,3,6][j.val]),.detour1 (fun j=>[0,3,2,5,4,1,8,6][j.val])][s.val])][r.val]⟩
  | 2 => ⟨6,5,2,0,fun r=>[(fun s=>[.detour1 (fun j=>[0,8,5,2,1,4,3,6][j.val]),.detour2 (fun j=>[0,1,8,5,4,3,2,7,6][j.val]),.triangle 2 5 8,.detour2 (fun j=>[0,1,4,3,8,5,2,7,6][j.val])][s.val]),(fun s=>[.triangle 3 6 7,.triangle 3 6 7,.triangle 2 5 8,.triangle 3 6 7][s.val]),(fun s=>[.detour1 (fun j=>[0,8,5,2,1,4,3,6][j.val]),.detour2 (fun j=>[0,1,8,5,2,3,4,7,6][j.val]),.triangle 2 5 8,.detour2 (fun j=>[0,1,2,3,8,5,4,7,6][j.val])][s.val]),(fun s=>[.triangle 5 6 7,.triangle 5 6 7,.triangle 2 5 8,.triangle 5 6 7][s.val])][r.val]⟩
  | _ => ⟨0,0,0,0,fun _ _=>.failure⟩

private def into (E : Edge 7) : Edge 9 := fun i j=>
  if valid : i.val<7 ∧ j.val<7 then E ⟨i.val,valid.1⟩ ⟨j.val,valid.2⟩ else false

private def checked (E : Edge 7) (D : Plan) : Bool :=
  E D.left D.right && (List.finRange 4).all (fun r=>(List.finRange 4).all (fun s=>
    Odd34TriangleCertificates10.check (q:=6) (n:=2)
      (augment (augment (augment (augment (into E) (D.left.castAdd 2) 7)
        (D.right.castAdd 2) 8) ((slot D.nearLeft r).castAdd 2) 7)
        ((slot D.nearRight s).castAdd 2) 8) (D.routes r s)))

private theorem valid (mode : Nat) (lo : mode<3) :
    checked (matrix (targetFlag mode)) (plan mode)=true := by
  rcases (show mode=0 ∨ mode=1 ∨ mode=2 by omega) with rfl|rfl|rfl <;> decide +kernel

private theorem losses (mode : Nat) (lo : mode<3) (h : Fin 4) :
    score (targetFlag mode) h≤15 := by
  rcases (show mode=0 ∨ mode=1 ∨ mode=2 by omega) with rfl|rfl|rfl
  · exact (show ∀ h : Fin 4,score (targetFlag 0) h≤15 from by decide +kernel) h
  · exact (show ∀ h : Fin 4,score (targetFlag 1) h≤15 from by decide +kernel) h
  exact (show ∀ h : Fin 4,score (targetFlag 2) h≤15 from by decide +kernel) h

private theorem augmented {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (apart : ∀ a b,P.vertex a≠Q.vertex b) (extra : Fin 2→Exterior P Q apart)
    (E : Edge 9) (u v : Fin 9)
    (known : ∀ i j,E i j=true→G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val)
    (edge : G.Adj (labelled P Q apart extra u).val (labelled P Q apart extra v).val) :
    ∀ i j,augment E u v i j=true→G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
  intro i j data
  rcases Bool.or_eq_true_iff.mp data with old|new
  · exact known i j old
  rcases (of_decide_eq_true new : (i=u ∧ j=v) ∨ (i=v ∧ j=u)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact edge
  exact edge.symm

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ) (stock : p+17≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  let Z := Exterior P Q apart
  have none h (fit : h+3≤6) :
      ¬Nonempty (FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : Z)=>
          G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2) := by
    rintro ⟨fan⟩
    exact Odd34TriangleDouble10.reject_fan G P Q apart minimum margin stock free standard detour
      (by decide) ⟨h,by omega⟩ fan
  obtain ⟨mode,lo,actual,covered⟩ :=
    Odd34TriangleSixProfiles10.profile G P Q apart minimum margin free standard detour none
  let D := plan mode
  have obtainHit (source : Fin 7) (h : Fin 4) :
      ∃ (x : Z) (r : Fin 4),G.Adj (Q.vertex source) x.val.val ∧ G.Adj (Q.vertex (slot h r)) x.val.val := by
    let raw : Finset Z := Finset.univ.filter (fun x=>G.Adj (Q.vertex source) x.val.val)
    have minRaw := Odd34TriangleFour10.outside_count G minimum P Q apart standard source raw
      (fun z=>by simp [raw])
    by_contra! absent
    have upper := covered h raw (fun z mem r=>absent z r (Finset.mem_filter.mp mem).2)
    have bound := losses mode lo h
    change 2*δ≤p+2+2*6+2*raw.card at minRaw
    omega
  obtain ⟨x,r,x0,xr⟩ := obtainHit D.left D.nearLeft
  obtain ⟨y,s,y0,ys⟩ := obtainHit D.right D.nearRight
  have result : checked (matrix (targetFlag mode)) D=true := valid mode lo
  obtain ⟨xyBase,routes⟩ := Bool.and_eq_true_iff.mp result
  have distinct : x≠y := fun eq=>free _ _ _ ((actual _ _).mp xyBase) x0 (eq.symm ▸ y0)
  let extra (i : Fin 2) : Z := if i=0 then x else y
  have once : Function.Injective extra := by
    intro i j eq
    have options (k : Fin 2) : k=0 ∨ k=1 := by omega
    rcases options i with rfl|rfl <;> rcases options j with rfl|rfl <;>
      simp_all [extra,Ne.symm distinct]
  have old (i j : Fin 9) (edge : into (matrix (targetFlag mode)) i j=true) :
      G.Adj (labelled P Q apart extra i).val (labelled P Q apart extra j).val := by
    unfold into at edge
    split at edge
    · rename_i bounds
      rw [labelQ G P Q apart extra i bounds.1,labelQ G P Q apart extra j bounds.2]
      exact (actual _ _).mp edge
    contradiction
  have labelLeft : (labelled P Q apart extra 7).val=x.val.val := by
    change (labelled P Q apart extra ((0 : Fin 2).natAdd 7)).val=x.val.val
    rw [labelled,Fin.addCases_right]
    rfl
  have labelRight : (labelled P Q apart extra 8).val=y.val.val := by
    change (labelled P Q apart extra ((1 : Fin 2).natAdd 7)).val=y.val.val
    rw [labelled,Fin.addCases_right]
    rfl
  have liftOld (i : Fin 7) : (labelled P Q apart extra (i.castAdd 2)).val=Q.vertex i := by
    rw [labelled,Fin.addCases_left]
    rfl
  have edge0 : G.Adj (labelled P Q apart extra (D.left.castAdd 2)).val
      (labelled P Q apart extra 7).val := by simpa only [liftOld,labelLeft] using x0
  have edge1 : G.Adj (labelled P Q apart extra (D.right.castAdd 2)).val
      (labelled P Q apart extra 8).val := by simpa only [liftOld,labelRight] using y0
  have edge2 : G.Adj (labelled P Q apart extra ((slot D.nearLeft r).castAdd 2)).val
      (labelled P Q apart extra 7).val := by simpa only [liftOld,labelLeft] using xr
  have edge3 : G.Adj (labelled P Q apart extra ((slot D.nearRight s).castAdd 2)).val
      (labelled P Q apart extra 8).val := by simpa only [liftOld,labelRight] using ys
  apply Odd34TriangleCertificates10.realize G P Q apart extra once free detour (D.routes r s)
  · exact augmented G P Q apart extra _ _ _
          (augmented G P Q apart extra _ _ _ (augmented G P Q apart extra _ _ _
            (augmented G P Q apart extra _ _ _ old edge0) edge1) edge2) edge3
  exact List.all_eq_true.mp (List.all_eq_true.mp routes r (List.mem_finRange _)) s (List.mem_finRange _)

#check extend
#print axioms extend
end Erdos556External.Odd34TriangleSix10
