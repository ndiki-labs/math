module
import all OddLowFirstClean
import all OddSmallFirstOrder
import all OddSmallFirstPaths
import all OddLowFirstPaths
import all Erdos556External.ActualFamilyEdgeCount

namespace Erdos556External.OddLowFirstDeparture

open Erdos556 RamseyC9 SimpleGraph BipartiteLayerTransport LayerRoutes
open OddLowFirstClean Odd62FirstBipartiteClean Odd62DensePaths
set_option autoImplicit false

theorem of_bipartition
    {N m : Nat} (lo : 15≤m) (hi : m≤16)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (size : vertices.length=4*m)
    (enough : 4*m*m-2*m+2≤(colourGraph colour sym c).edgeCountIn vertices)
    (part : {v : Fin N // v∈vertices} → Bool)
    (cross : ∀ x y : {v : Fin N // v∈vertices},
      colour x.val y.val=c → x≠y → part x≠part y) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c := by
  classical
  let G := colourGraph colour sym c
  let H := (InitialCoreConnectivity.actualGraph G).induce {v | v∈vertices}
  have proper (x y : {v : Fin N // v∈vertices}) (adjacent : H.Adj x y) : part x≠part y :=
    cross x y adjacent.2 (fun equal=>adjacent.1 (congrArg Subtype.val equal))
  have order : Nat.card {v : Fin N // v∈vertices}=4*m := by
    simpa only [←Nat.card_eq_fintype_card] using (ActualCoreComponents.family_order vertices distinct).trans size
  have edges : Nat.card H.edgeSet=G.edgeCountIn vertices := by
    simpa only [←SimpleGraph.card_edgeSet,←Nat.card_eq_fintype_card] using
      (ActualFamilyEdgeCount.eq_edgeCountIn G vertices distinct)
  obtain ⟨budget,⟨C⟩⟩ := clean_even H lo hi part proper
    (by rwa [←Nat.card_eq_fintype_card])
    (by rwa [←SimpleGraph.card_edgeSet,←Nat.card_eq_fintype_card,edges])
  let : Fintype C.carrier := C.finite
  let side := part ∘ C.included
  let physical : C.carrier ↪ Fin N := C.included.trans ⟨Subtype.val,Subtype.val_injective⟩
  let sides : Bool → List (Fin N) := fun i=>(shore side i).toList.map physical
  have partOf (v : C.carrier) (i : Bool) : physical v∈sides i ↔ side v=i := by
    constructor
    · intro mem
      obtain ⟨w,hw,e⟩ := List.mem_map.mp mem
      have same := physical.injective e
      exact same ▸ (mem_shore side i w).mp (Finset.mem_toList.mp hw)
    · intro h
      exact List.mem_map.mpr ⟨v,Finset.mem_toList.mpr ((mem_shore side i v).mpr h),rfl⟩
  have partPoint (v : C.carrier) : physical v∈pool sides := by
    have member := (partOf v (side v)).mpr rfl
    cases s : side v
    · exact List.mem_append_left _ (s ▸ member)
    · exact List.mem_append_right _ (s ▸ member)
  have pickup (i : Bool) (v : Fin N) (mem : v∈sides i) :
      ∃ x : C.carrier,side x=i ∧ physical x=v := by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp mem
    exact ⟨x,(mem_shore side i x).mp (Finset.mem_toList.mp hx),e⟩
  refine ⟨sides,?_,?_,?_,?_,?_⟩
  · intro i j x hx y hy diff k low high p
    obtain ⟨a,ha,rfl⟩ := pickup i x hx
    obtain ⟨b,hb,rfl⟩ := pickup j y hy
    have p' : parity (side a) (side b) k := by rw [ha,hb];exact p
    let cleaned := H.comap C.included
    have many (s : Bool) : required m (defect H part)≤(shore side s).card := by
      rw [card_shore]
      exact C.shores s
    have minimum (v : C.carrier) : 13≤cleaned.degree v := by
      rw [←card_neighborSet_eq_degree,←Nat.card_eq_fintype_card]
      exact C.minimum v
    have base : defect cleaned side≤defect H part := C.defect_le
    have path : ∃ P : Erdos556.OddWindows.Path cleaned.Adj (k+1),
        P.vertex ⟨0,by omega⟩=a ∧ P.vertex ⟨k,by omega⟩=b := by
      unfold required at many
      by_cases small : defect H part≤24
      · simp only [if_pos small] at many
        exact OddLowFirstPaths.exact_path cleaned side (fun x y e=>proper _ _ e) (capacity:=m+1)
          (by simpa only [Nat.add_assoc] using many) minimum (by omega)
          a b (fun h=>diff (congrArg physical h)) k low (by omega) p'
      simp only [if_neg small] at many
      exact OddSmallFirstPaths.exact_path cleaned side (fun x y e=>proper _ _ e) (capacity:=m+1)
        (by simpa only [Nat.add_assoc] using many) minimum (by omega)
        a b (fun h=>diff (congrArg physical h)) k low (by omega) p'
    obtain ⟨P,first,last⟩ := path
    exact ⟨{
      path := {
        vertex := fun t=>physical (P.vertex t)
        injective := fun _ _ e=>P.injective (physical.injective e)
        step := fun t=>(P.step t).2 }
      starts := congrArg physical first
      ends := congrArg physical last
      inside := fun t=>partPoint (P.vertex t)
    }⟩
  · intro i
    exact (Finset.nodup_toList _).map physical.injective
  · intro i x hx y hy same
    obtain ⟨a,ha,rfl⟩ := pickup i x hx
    obtain ⟨b,hb,e⟩ := pickup (!i) y hy
    have h := physical.injective (same.trans e.symm)
    have contra : i = !i := ha.symm.trans ((congrArg side h).trans hb)
    cases i <;> cases contra
  · intro i x hx y hy neq ed
    obtain ⟨a,ha,rfl⟩ := pickup i x hx
    obtain ⟨b,hb,rfl⟩ := pickup i y hy
    have e : H.Adj (C.included a) (C.included b) := ⟨neq,ed⟩
    exact proper _ _ e (ha.trans hb.symm)
  · have cover := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset C.carrier))
      (fun x=>side x=false)
    have opp : ∀ x : C.carrier, (¬side x=false) ↔ side x=true := by intro x;cases side x <;> simp
    simp only [pool,sides,List.length_append,List.length_map,Finset.length_toList]
    unfold shore
    simpa only [opp,Finset.card_univ] using C.size.trans_eq cover.symm


theorem from_first_order {N m : Nat} (lo : 15≤m) (hi : m≤16)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (size : vertices.length=4*m)
    (enough : 4*m*m-2*m+2≤(colourGraph colour sym c).edgeCountIn vertices) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c := by
  obtain ⟨part,cross⟩ := OddSmallFirstOrder.first_bipartite (by omega) colour sym c
    absence vertices distinct size enough
  exact of_bipartition lo hi colour sym c vertices distinct size enough part cross

#print axioms from_first_order
end Erdos556External.OddLowFirstDeparture
