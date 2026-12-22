module
import all C37RankedProfileRows
import all C37BridgeDispatch
import all C51MinimumListCuts
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.ActualCoreComponents

/-! Apply the complete C43 cut profile to the actual core of a colour. -/
namespace Erdos556External.C37RankedProfileConnectivity

open Erdos556 SimpleGraph RamseyC9
open C37RankedProfileRows

set_option autoImplicit false
set_option maxRecDepth 8192

theorem connected {n : Nat} (ambient : Graph n) (family : List (Fin n))
    (distinct : family.Nodup) (late : 73≤family.length) (top : family.length≤145)
    (minimum : ∀ x∈family,degree family.length≤ambient.degreeIn family x)
    (proper : ∀ xs : List (Fin n),xs.Nodup → xs.length<family.length →
      ambient.edgeCountIn xs≤ceiling xs.length)
    (above : ceiling family.length<ambient.edgeCountIn family)
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 37) :
    ∀ D : Set {v : Fin n // v∈family},D.ncard<links family.length →
      (((InitialCoreConnectivity.actualGraph ambient).induce {v | v∈family}).induce Dᶜ).Connected := by
  classical
  let V := {v : Fin n // v∈family}
  let _ : Fintype V := (inferInstance : Fintype ↥{v : Fin n | v∈family})
  let G : SimpleGraph V := (InitialCoreConnectivity.actualGraph ambient).induce {v | v∈family}
  let emb : V ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have info := C37RankedProfileData.rowSizes late top
  have once : family.attach.Nodup := by
    apply List.Nodup.of_map (f:=Subtype.val)
    simpa using distinct
  have familyDegree (x : V) : degree family.length≤TwoPathExtension.degree G.Adj x := by
    change degree family.length≤TwoPathExtension.degree ((InitialCoreConnectivity.actualGraph ambient).induce {v|v∈family}).Adj x
    rw [ActualCoreComponents.family_degree ambient family distinct x]
    exact minimum x.val x.property
  apply C51MinimumListCuts.connectedAfterDeletion G family.attach once (fun x => List.mem_attach family x)
    (by rw [List.length_attach];exact info.1)
  intro D S A B few minimumCut allRemoved partition first last noCross
  change S.length<C37RankedProfileData.links family.length at few
  have solve (L R : List V) (shape : (L++S++R).Perm family.attach) (leftSome : L≠[]) (rightSome : R≠[])
      (separated : ∀ x∈L,∀ y∈R,¬G.Adj x y) (sorted : L.length≤R.length) : False := by
    let l := L.map emb
    let s := S.map emb
    let r := R.map emb
    have mapped : (l++s++r).Perm family := by
      have p := shape.map emb
      have attached : family.attach.map emb=family := List.attach_map_subtype_val family
      rw [attached] at p
      simpa only [l,s,r,List.map_append] using p
    have ambientCross (x : Fin n) (hx : x∈l) (y : Fin n) (hy : y∈r) : ¬ambient.Adj x y := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact separated a ha b hb
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L leftSome
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil R rightSome
    have floorLeft := ActualSeparatorBudget.side_order_of_actual_degree ambient family l s r
      mapped ambientCross (emb x) (List.mem_map_of_mem hx) (minimum x.val x.property)
    have swap₁ : (r++s++l).Perm (l++(r++s)) := List.perm_append_comm
    have swap₂ : (r++s).Perm (s++r) := List.perm_append_comm
    have swap : (r++s++l).Perm (l++s++r) := by
      simpa only [List.append_assoc] using swap₁.trans (swap₂.append_left l)
    have floorRight := ActualSeparatorBudget.side_order_of_actual_degree ambient family r s l
      (swap.trans mapped) (fun u hu v hv e=>ambientCross v hv u hu (ambient.symmetric e))
      (emb y) (List.mem_map_of_mem hy) (minimum y.val y.property)
    have stock : (l++s++r).length=family.length := mapped.length_eq
    have sizeS : s.length=S.length := by simp [s]
    have sizeL : l.length=L.length := by simp [l]
    have sizeR : r.length=R.length := by simp [r]
    have rightPositive : 0<r.length := by simpa [sizeR] using List.length_pos_of_mem hy
    have leftPositive : 0<l.length := by simpa [sizeL] using List.length_pos_of_mem hx
    have shapeMass : (l++s).length+(s++r).length=family.length+s.length := by
      simp only [List.length_append] at stock ⊢
      omega
    have allOnce := mapped.nodup_iff.mpr distinct
    have rightOnce : (s++r).Nodup :=
      (List.nodup_append.mp (show (l++(s++r)).Nodup from by
        simpa only [List.append_assoc] using allOnce)).2.1
    have lCap := proper (l++s) (List.nodup_append.mp allOnce).1 (by
      simp only [List.length_append] at stock ⊢
      omega)
    have rCap := proper (s++r) rightOnce (by
      simp only [List.length_append] at stock ⊢
      omega)
    have rawLeft := proper l (List.nodup_append.mp (List.nodup_append.mp allOnce).1).1 (by
      simp only [List.length_append] at stock
      omega)
    have rawRight := proper r (List.nodup_append.mp allOnce).2.1 (by
      simp only [List.length_append] at stock
      omega)
    have decision := covers (t:=s.length) (a:=(l++s).length) (b:=(s++r).length) late top
      (by omega) (by simpa only [List.length_append] using floorLeft)
      (by simp only [List.length_append];omega) shapeMass
    have degreeRows (z : Fin n) (hz : z∈l++s++r) :
        degree family.length≤ambient.degreeIn (l++s++r) z := by
      rw [show ambient.degreeIn (l++s++r) z=ambient.degreeIn family z from mapped.countP_eq _]
      exact minimum z (mapped.subset hz)
    have every (v : V) : v∈L++S++R := shape.symm.subset (List.mem_attach _ v)
    have lOnce := shape.nodup_iff.mpr once
    have upper := C37BridgeDispatch.actual G ambient emb (fun _ _ => Iff.rfl)
      D minimumCut L S R lOnce every allRemoved leftSome rightSome separated familyDegree degreeRows
      (by simpa only [List.length_append,sizeL,sizeS] using lCap)
      (by simpa only [List.length_append,sizeS,sizeR] using rCap)
      (by simpa only [sizeL] using rawLeft) (by simpa only [sizeR] using rawRight) avoid
      (by simpa only [List.length_append,sizeL,sizeS,sizeR] using decision)
    change ambient.edgeCountIn (l++s++r)≤ceiling family.length at upper
    rw [ambient.edgeCountIn_perm mapped] at upper
    exact (not_lt_of_ge upper) above
  by_cases sorted : A.length≤B.length
  · exact solve A B partition first last noCross sorted
  have moveStart : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
  have moveMiddle : (B++S).Perm (S++B) := List.perm_append_comm
  have moved : (B++S++A).Perm (A++S++B) := by
    simpa only [List.append_assoc] using moveStart.trans (moveMiddle.append_left A)
  exact solve B A (moved.trans partition) last first (fun a ha b hb e=>noCross b hb a ha e.symm) (by omega)

#print axioms connected
end Erdos556External.C37RankedProfileConnectivity
