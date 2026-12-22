module
public meta import Lean.PrivateName
import all Odd36FiveDetourScore
import all Odd36FiveDetourDense
import all Odd39FiveDetour
import all OddFourWindowCharges

namespace Erdos556External.Odd36FiveDetourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "oldFive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour name.getId))

macro "oldFiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

set_option maxHeartbeats 2500000 in
theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ) (long : 12≤p) (stock : 11≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤5,Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A (h : Nat) (room : h+3≤5) := firstRows T h room
  let row (h : Nat) (room : h+3≤5) (r : Fin 4) (z : Z) := G.Adj (A h room r).val z.val.val
  let count (h : Nat) (room : h+3≤5) (r : Fin 4) := Fintype.card {z // row h room r z}
  let score (h : Nat) (room : h+3≤5) := fourSum (count h room)
  let u (i : Fin 6) := contacts P (Q.vertex i)
  let v (i : Fin 6) := contacts Q (Q.vertex i)
  have room0 : 0+3≤5 := by decide
  have room2 : 2+3≤5 := by decide
  by_contra! noFan
  have exposure (h : Nat) (room : h+3 ≤ 5) :
      fourSum (fun i=>contacts Q (A h room i).val)+score h room≤Fintype.card Z+20 := by
    apply Nat.le_of_not_gt
    intro large
    have sufficient : Fintype.card Z+4*5+3*(2-1) <
        fourSum (fun i=>contacts Q (A h room i).val)+score h room+3 := by omega
    apply (noFan h room).false
    exact Classical.choice (OddFourWindowCharges.recruit G P Q apart detour (by decide : 4≤5)
      (by decide : 2≤2) h room sufficient)
  have boundedL := exposure 0 room0
  have boundedR := exposure 2 room2
  change v 0+v 1+v 2+v 3+score 0 room0≤Fintype.card Z+20 at boundedL
  change v 2+v 3+v 4+v 5+score 2 room2≤Fintype.card Z+20 at boundedR
  have leftScore : score 0 room0≤Fintype.card Z+3 := by
    apply Nat.le_of_not_gt
    intro large
    apply (noFan 0 room0).false
    exact Classical.choice (FourRowNonconsecutive.recruit (row 0 room0) 2 (by decide)
      (consecutive_disjoint G P Q apart detour 0 room0) large)
  have split (h : Nat) (room : h+3≤5) :
      4*δ≤fourSum (fun i=>contacts P (A h room i).val)+
        fourSum (fun i=>contacts Q (A h room i).val)+score h room := by
    have total := four_split G minimum P Q apart (A h room)
    unfold fourSum at total ⊢
    dsimp only at total ⊢
    rw [exterior_rows G P Q apart (A h room) 0,exterior_rows G P Q apart (A h room) 1,
      exterior_rows G P Q apart (A h room) 2,exterior_rows G P Q apart (A h room) 3] at total
    exact total
  have l := split 0 room0
  have r := split 2 room2
  change 4*δ≤u 0+u 1+u 2+u 3+(v 0+v 1+v 2+v 3)+score 0 room0 at l
  change 4*δ≤u 2+u 3+u 4+u 5+(v 2+v 3+v 4+v 5)+score 2 room2 at r
  have lp : u 0+u 1+u 2+u 3≤p+4 := by
    let S := T.window (D:=3) ⟨0,by decide⟩
    exact (oldFiveIncidence% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P S) (fun i j=>(S.vertex j).property i) standard
      (fun r=>(A 0 room0 r).val) id (fun _ _ e=>e) (fun _=>rfl)
  have vBound (i : Fin 6) : v i≤5 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have order := split_order G P Q apart
  change Fintype.card V=p+5+2+Fintype.card Z at order
  have rightScore : score 2 room2≤Fintype.card Z+3 := by
    apply Nat.le_of_not_gt
    intro large
    apply (noFan 2 room2).false
    exact Classical.choice (FourRowNonconsecutive.recruit (row 2 room2) 2 (by decide)
      (consecutive_disjoint G P Q apart detour 2 room2) large)
  have rp : u 2+u 3+u 4+u 5≤p+4 := by
    let S := T.window (D:=3) ⟨2,by decide⟩
    exact (oldFiveIncidence% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P S) (fun i j=>(S.vertex j).property i) standard
      (fun r=>(A 2 room2 r).val) id (fun _ _ e=>e) (fun _=>rfl)
  have all := contacts_total G P Q apart standard
  change (∑ j : Fin 6,u j)≤p+6 at all
  rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)] at all
  have lower : 22≤∑ i : Fin 6,v i := by
    rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)]
    by_cases common : ∃ z : Fin 6, G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z)
    · obtain ⟨z,first,last⟩ := common
      have sparse : 2*(u 2+u 3)<p+6 := by
        by_contra! enough
        exact standard (CommonNeighborExtension.extend_through_common
          (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) P (Q.vertex 2) (Q.vertex 3) (Q.vertex z)
          (fun e=>(by decide : (2:Fin 6)≠3) (Q.injective e))
          (fun i=>apart i 2) (fun i=>apart i 3) (fun i=>apart i z) first last.symm enough)
      omega
    have notShared (i : Fin 6) (di : i≠2) (dj : i≠3) : v i≤4 := by
      by_cases hit : G.Adj (Q.vertex i) (Q.vertex 2)
      · exact (oldFive% Erdos556External.Odd39FiveDetour.contact_missing_bound) G Q i 3 dj
          (fun edge=>common ⟨i,hit.symm,edge.symm⟩)
      exact (oldFive% Erdos556External.Odd39FiveDetour.contact_missing_bound) G Q i 2 di hit
    have s0 := notShared 0 (by decide) (by decide)
    have s1 := notShared 1 (by decide) (by decide)
    have s4 := notShared 4 (by decide) (by decide)
    have s5 := notShared 5 (by decide) (by decide)
    have central : v 2+v 3≤6 := by
      by_contra! enough
      exact common ((oldFive% Erdos556External.Odd39FiveDetour.common_of_seven) G Q (by
        change 7≤v 2+v 3
        omega))
    omega
  let M := Odd36FiveDetourMissing.missing G Q
  have capM := Odd36FiveDetourMissing.card_bound G Q
  change 2*M.card+(∑ i : Fin 6,v i)≤30 at capM
  by_cases empty : M.card=0
  · exact Odd36FiveDetourDense.impossible G minimum margin stock P Q apart standard (by
      intro i j ij endpoints z edges
      exact detour ((oldFive% Erdos556External.Odd39FiveDetour.close_almost_clique_fan)
        G P Q apart 0 2 (by decide) (by decide)
        (fun a b ne _=>Odd36FiveDetourMissing.complete G Q empty a b ne)
        i j ij endpoints z edges.1 edges.2))
  have blocked (D : Odd36FiveDetourPlans.Plan) (valid : Odd36FiveDetourPlans.Valid D)
      (free : ∀ e∈D.need,e∉M)
      (budget : (∑ i : Fin 6,v i)+v D.firstShared+v D.lastShared+
        (Odd36FiveDetourPlans.residue D false).card+(Odd36FiveDetourPlans.residue D true).card≤39) : False := by
    have noRepeat (side : Bool) (whereAt : Odd36FiveDetourPlans.AtWindow D side)
        (i j : Fin 4) (ordered : i<j) (z w : Z)
        (iz : G.Adj (Q.vertex (Odd36FiveDetourPlans.pick D side i)) z.val.val)
        (jz : G.Adj (Q.vertex (Odd36FiveDetourPlans.pick D side j)) z.val.val)
        (iw : G.Adj (Q.vertex (Odd36FiveDetourPlans.pick D side i)) w.val.val)
        (jw : G.Adj (Q.vertex (Odd36FiveDetourPlans.pick D side j)) w.val.val) : z=w := by
      have localWindow (h : Nat) (room : h+3≤5)
          (shape : ∀ k : Fin 4,(Odd36FiveDetourPlans.pick D side k).val=h+k.val) : z=w := by
        have put (k : Fin 4) (x : Z)
            (edge : G.Adj (Q.vertex (Odd36FiveDetourPlans.pick D side k)) x.val.val) :
            row h room k x := by
          have eq : Odd36FiveDetourPlans.pick D side k = ⟨h+k.val,by have := k.isLt;omega⟩ :=
            Fin.ext (shape k)
          rw [eq] at edge
          exact edge
        have zi := put i z iz
        have zj := put j z jz
        have wi := put i w iw
        have wj := put j w jw
        by_cases near : i.val+1=j.val
        · exact ((consecutive_disjoint G P Q apart detour h room i j near z) ⟨zi,zj⟩).elim
        by_contra different
        let sample (x : Fin 2) := if x=0 then z else w
        have finite (x : Fin 2) : x=0 ∨ x=1 := by omega
        have once : Function.Injective sample := by
          intro x y eq
          rcases finite x with rfl|rfl <;> rcases finite y with rfl|rfl
          · rfl
          · exact (different (by simpa [sample] using eq)).elim
          · exact (different (by simpa [sample] using eq.symm)).elim
          rfl
        apply (noFan h room).false
        refine ⟨i,j,by omega,sample,once,?_,?_⟩
        · intro x
          rcases finite x with rfl|rfl
          · exact zi
          exact wi
        intro x
        rcases finite x with rfl|rfl
        · exact zj
        exact wj
      rcases whereAt with front|center|back
      · exact localWindow 0 (by decide) front
      · exact localWindow 1 (by decide) center
      exact localWindow 2 (by decide) back
    have bill := Odd36FiveDetourScore.bill G minimum margin P Q apart D valid free detour noRepeat
    change 2*(p+21)≤(∑ i : Fin 6,u i)+u D.firstShared+u D.lastShared+
      (∑ i : Fin 6,v i)+v D.firstShared+v D.lastShared+
        (Odd36FiveDetourPlans.residue D false).card+(Odd36FiveDetourPlans.residue D true).card at bill
    have allP := contacts_total G P Q apart standard
    change (∑ i : Fin 6,u i)≤p+6 at allP
    have a := Odd36FiveDetourMissing.core G Q D free valid.2.2.2.2.2.2.2.2.1.symm valid.2.2.2.2.2.2.1
    have b := Odd36FiveDetourMissing.core G Q D free valid.2.2.2.2.2.2.2.2.2.symm valid.2.2.2.2.2.2.2.1
    apply standard
    apply CommonNeighborExtension.extend_through_common (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      P (Q.vertex D.firstShared) (Q.vertex D.lastShared) (Q.vertex D.common)
      (fun eq=>valid.2.2.2.2.2.1 (Q.injective eq))
      (fun k=>apart k D.firstShared) (fun k=>apart k D.lastShared)
      (fun k=>apart k D.common) a b.symm
    change p+6≤2*(u D.firstShared+u D.lastShared)
    omega
  by_cases small : M.card≤2
  · obtain ⟨D,valid,free,loss⟩ := Odd36FiveDetourPlans.chooseTwo M small
    have l := vBound D.firstShared
    have r := vBound D.lastShared
    exact blocked D valid free (by omega)
  obtain ⟨D,valid,free⟩ := Odd36FiveDetourPlans.chooseFour M (by omega)
  have loss := valid.2.2.2.2.1
  have l := vBound D.firstShared
  have r := vBound D.lastShared
  exact blocked D valid free (by omega)

#print axioms recruit
end Erdos556External.Odd36FiveDetourRecruit
