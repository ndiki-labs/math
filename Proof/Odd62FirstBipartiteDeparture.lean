module
import all Odd62ActualLayerStop
import all Odd62FirstBipartiteColour
import all Odd62DensePaths

/-! A bipartite family at the first exceptional order already yields
the actual departure consumed by the C125 and C127 stopping argument. -/
namespace Erdos556External.Odd62FirstBipartiteDeparture

open SimpleGraph BipartiteLayerTransport LayerRoutes
open Odd62FirstBipartiteClean Odd62FirstBipartiteColour Odd62DensePaths
open RamseyC9
set_option autoImplicit false

theorem from_first_order
    {N m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (size : vertices.length=4*m+1)
    (enough : 4*m*m+2≤(colourGraph colour sym c).edgeCountIn vertices)
    (part : {v : Fin N // v∈vertices} → Bool)
    (cross : ∀ x y : {v : Fin N // v∈vertices},
      colour x.val y.val=c → x≠y → part x≠part y) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c := by
  classical
  let G := colourGraph colour sym c
  let H := (InitialCoreConnectivity.actualGraph G).induce {v | v∈vertices}
  have proper (x y : {v : Fin N // v∈vertices}) (adjacent : H.Adj x y) : part x≠part y :=
    cross x y adjacent.2 (fun equal=>adjacent.1 (congrArg Subtype.val equal))
  have order : Nat.card {v : Fin N // v∈vertices}=4*m+1 := by
    simpa only [←Nat.card_eq_fintype_card] using (ActualCoreComponents.family_order vertices distinct).trans size
  have edges : Nat.card H.edgeSet=G.edgeCountIn vertices := by
    simpa only [←SimpleGraph.card_edgeSet,←Nat.card_eq_fintype_card] using
      (ActualFamilyEdgeCount.eq_edgeCountIn G vertices distinct)
  have budget : defect H part≤2*m-2 := by
    apply defect_first_order H part
    · rw [←Nat.card_eq_fintype_card]
      exact order
    · rw [←SimpleGraph.card_edgeSet,←Nat.card_eq_fintype_card,edges]
      exact enough
  obtain ⟨C⟩ := clean_actual_first_order lo hi colour sym c vertices distinct size enough part cross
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
    obtain ⟨P,first,last⟩ := cleaned_exact_paths H part proper lo hi budget C a b
      (fun h=>diff (congrArg physical h)) k low high p'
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

#print axioms from_first_order
end Erdos556External.Odd62FirstBipartiteDeparture
