module
import all C33Shore
import all C33Cuts
import all C51MinimumListCuts
import all Erdos556External.ActualSeparatorBudget
import all Erdos556External.ActualCoreComponents
import all C33Basis

-- C33BridgeDispatch
section
/-! Consume the reflected paid cut on the actual minimum-separator
partition of the ambient colour graph. -/
namespace Erdos556External.C33BridgeDispatch

open Erdos556 SimpleGraph RamseyC9 Even47Numerics

universe u
set_option autoImplicit false

private theorem sideActual {V : Type u} [Fintype V] {n s d : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed,d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (raw : ambient.edgeCountIn (R.map embed)≤f R.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 33)
    (witness : C33BridgeNumbers.Side f s d S.length (A.length+S.length) (S.length+R.length)) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  obtain ⟨h,cost,test⟩ := witness
  have rLength : S.length+R.length-S.length=R.length := by omega
  rcases test with route | localCheck | crossCheck
  · rw [Nat.add_sub_cancel,rLength] at route
    rcases route with ⟨lower,k,ready⟩ | ⟨lower,k,ready⟩ | ⟨j,c,contacts,ready⟩ | ⟨tracks,ready⟩
    · exact C33AdaptiveCut.bound G ambient embed relation D minimal A S R once cover removed
        someA someR split minCore minRows right avoid cost ready
    · exact C33FarCut.bound G ambient embed relation D minimal A S R once cover removed
        someA someR split minCore minRows right avoid cost ready
    · exact C33NearCut.bound G ambient embed relation D minimal A S R once cover removed
        someA someR split minCore minRows right avoid cost ready
    exact C33PackedPaid.bound G ambient embed relation D minimal A S R once cover removed
      someA someR split minCore minRows right avoid cost ready
  all_goals
    have unique : (A.map embed++S.map embed++R.map embed).Nodup := by
      simpa only [List.map_append] using once.map embed.injective
    have noCross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact fun e=>split u hu v hv ((relation u v).2 e)
    have price : f (S.length+R.length)+pairs (A.map embed++S.map embed).length-
        pairs (S.map embed).length-(h+1)≤f s := by
      simpa only [List.length_append,List.length_map] using cost
  · unfold C33BridgeNumbers.Local at localCheck
    rw [Nat.add_sub_cancel] at localCheck
    have result := C33LocalPaid.bound ambient (A.map embed) (S.map embed) (R.map embed)
      unique noCross minRows (by simpa only [List.length_map] using localCheck) right avoid
    exact result.trans price
  unfold C33BridgeNumbers.Crossing at crossCheck
  rw [Nat.add_sub_cancel,rLength] at crossCheck
  exact C33CrossingPaid.bound ambient (A.map embed) (S.map embed) (R.map embed) unique noCross minRows
    (by simpa only [List.length_map] using crossCheck.1) right raw price
    (by simpa only [List.length_map,List.length_append] using crossCheck.2) avoid

theorem actual {V : Type u} [Fintype V] {n s d : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed++S.map embed++R.map embed,
      d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (left : ambient.edgeCountIn ((A.map embed)++(S.map embed))≤f (A.length+S.length))
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (rawA : ambient.edgeCountIn (A.map embed)≤f A.length)
    (rawR : ambient.edgeCountIn (R.map embed)≤f R.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 33)
    (cert : C33BridgeNumbers.Paid f s d S.length (A.length+S.length) (S.length+R.length)) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  rcases cert with old | newer | other
  · have onceMapped : (A.map embed++S.map embed++R.map embed).Nodup := by
      simpa only [List.map_append] using once.map embed.injective
    have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) :
        ¬ambient.Adj x y := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact fun e => split a ha b hb ((relation a b).2 e)
    exact C51HamiltonPaidDispatch.actual ambient _ _ _ onceMapped cross minRows
      (by simpa only [List.length_append,List.length_map] using left)
      (by simpa only [List.length_append,List.length_map] using right) avoid
      (by simpa only [List.length_append,List.length_map] using old)
  · exact sideActual G ambient embed relation D minimal A S R once cover removed someA someR split minCore
      (fun x hx => minRows x (List.mem_append_left _ (List.mem_append_left _ hx))) right rawR avoid newer
  have move1 : (R++S++A).Perm (A++(R++S)) := List.perm_append_comm
  have move2 : (R++S).Perm (S++R) := List.perm_append_comm
  have swap : (R++S++A).Perm (A++S++R) := by
    simpa only [List.append_assoc] using move1.trans (move2.append_left A)
  have swapMapped : (R.map embed++S.map embed++A.map embed).Perm (A.map embed++S.map embed++R.map embed) := by
    simpa only [List.map_append] using swap.map embed
  have swappedDegree (x : Fin n) (hx : x∈R.map embed) :
      d≤ambient.degreeIn (R.map embed++S.map embed++A.map embed) x := by
    rw [show ambient.degreeIn (R.map embed++S.map embed++A.map embed) x=
      ambient.degreeIn (A.map embed++S.map embed++R.map embed) x from swapMapped.countP_eq _]
    exact minRows x (List.mem_append_right _ hx)
  have swappedRight : ambient.edgeCountIn (S.map embed++A.map embed)≤f (S.length+A.length) := by
    rw [ambient.edgeCountIn_perm List.perm_append_comm,Nat.add_comm]
    exact left
  have alternative : C33BridgeNumbers.Side f s d S.length (R.length+S.length) (S.length+A.length) := by
    rwa [Nat.add_comm R.length S.length,Nat.add_comm S.length A.length]
  have paid := sideActual G ambient embed relation D minimal R S A
    (swap.nodup_iff.mpr once) (fun x => swap.symm.subset (cover x)) removed someR someA
    (fun x hx y hy e=>split y hy x hx e.symm) minCore swappedDegree swappedRight rawA avoid alternative
  rwa [ambient.edgeCountIn_perm swapMapped] at paid

#print axioms actual
end Erdos556External.C33BridgeDispatch
end

-- C33RankedProfileConnectivity
section
/-! Apply the complete C43 cut profile to the actual core of a colour. -/
namespace Erdos556External.C33RankedProfileConnectivity

open Erdos556 SimpleGraph RamseyC9
open C33RankedProfileRows

set_option autoImplicit false
set_option maxRecDepth 8192

theorem connected {n : Nat} (ambient : Graph n) (family : List (Fin n))
    (distinct : family.Nodup) (late : 65≤family.length) (top : family.length≤129)
    (minimum : ∀ x∈family,degree family.length≤ambient.degreeIn family x)
    (proper : ∀ xs : List (Fin n),xs.Nodup → xs.length<family.length →
      ambient.edgeCountIn xs≤ceiling xs.length)
    (above : ceiling family.length<ambient.edgeCountIn family)
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 33) :
    ∀ D : Set {v : Fin n // v∈family},D.ncard<links family.length →
      (((InitialCoreConnectivity.actualGraph ambient).induce {v | v∈family}).induce Dᶜ).Connected := by
  classical
  let V := {v : Fin n // v∈family}
  let _ : Fintype V := (inferInstance : Fintype ↥{v : Fin n | v∈family})
  let G : SimpleGraph V := (InitialCoreConnectivity.actualGraph ambient).induce {v | v∈family}
  let emb : V ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have info := C33RankedProfileData.rowSizes late top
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
  change S.length<C33RankedProfileData.links family.length at few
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
    have upper := C33BridgeDispatch.actual G ambient emb (fun _ _ => Iff.rfl)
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
end Erdos556External.C33RankedProfileConnectivity
end

-- C33RankedConnectivity
section
namespace Erdos556External.C33RankedConnectivity

open Erdos556 SimpleGraph RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem sameCeiling (s : Fin 130) :
    Odd16Ramp.fastCap 16 s.val = C33RankedProfileRows.ceiling s.val := by
  have check : ∀ j : Fin 130,
      Odd16Ramp.fastCap 16 j.val = C33RankedProfileRows.ceiling j.val := by decide +kernel
  exact check s

private theorem sameParameters (s : Fin 130) (late : 65≤s.val) :
    Odd16Ramp.minimumDegree 16 s.val = C33RankedProfileRows.degree s.val ∧
      Odd16LateRows.links s.val = C33RankedProfileRows.links s.val := by
  have check : ∀ j : Fin 130,65≤j.val →
      Odd16Ramp.minimumDegree 16 j.val = C33RankedProfileRows.degree j.val ∧
        Odd16LateRows.links j.val = C33RankedProfileRows.links j.val := by decide +kernel
  exact check s late

private theorem ceiling_eq {s : Nat} (top : s≤129) :
    Odd16Ramp.ceiling 16 s = C33RankedProfileRows.ceiling s := by
  rw [←Odd16Ramp.fastCap_eq (by decide : 16≤16) (by decide : 16≤16)]
  exact sameCeiling ⟨s,by omega⟩

theorem late :
    ∀ (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle 33 colour →
    ∀ K : Odd16Ramp.Core 16 (colourGraph colour sym c), 65≤K.vertices.length →
    ∀ D : Set {v : Fin 129 // v∈K.vertices}, D.ncard<Odd16LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  intro colour sym c absence K late
  have params := sameParameters ⟨K.vertices.length,by have top := K.upper;omega⟩ late
  have avoid : ¬ExteriorBlockReduction.ContainsExact (colourGraph colour sym c) 33 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have coreDegree (v : Fin 129) (hv : v∈K.vertices) :
      C33RankedProfileRows.degree K.vertices.length ≤ (colourGraph colour sym c).degreeIn K.vertices v := by
    rw [←params.1]
    exact K.minimum (by omega) v hv
  have coreProper (xs : List (Fin 129)) (once : xs.Nodup) (short : xs.length<K.vertices.length) :
      (colourGraph colour sym c).edgeCountIn xs ≤ C33RankedProfileRows.ceiling xs.length := by
    rw [←ceiling_eq (by have top := K.upper;omega)]
    exact K.proper xs once short
  have coreAbove : C33RankedProfileRows.ceiling K.vertices.length <
      (colourGraph colour sym c).edgeCountIn K.vertices := by
    rw [←ceiling_eq K.upper]
    exact K.above
  intro D few
  exact C33RankedProfileConnectivity.connected (colourGraph colour sym c) K.vertices K.distinct
    late K.upper coreDegree coreProper coreAbove avoid D (by rwa [←params.2])

#print axioms late
end Erdos556External.C33RankedConnectivity
end
