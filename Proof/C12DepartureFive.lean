module
import all C12RootedFour
import all C12Ear
import all C16DepartureSeven
import all CroppedUnorderedGapBudget
import all C30SafeSupportRoutes
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.C12DepartureFive

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

private theorem walk_of_indexed {V : Type u} {H : SimpleGraph V} {q : Nat}
    (P : Path H.Adj (q+1)) :
    ∃ w : H.Walk (P.vertex ⟨0,by omega⟩) (P.vertex ⟨q,by omega⟩),
      w.length=q ∧ w.support=List.ofFn P.vertex := by
  induction q with
  | zero =>
    refine ⟨Walk.nil,rfl,?_⟩
    simp [List.ofFn_succ]
  | succ q ih =>
    let tail : Path H.Adj (q+1) :=
      ⟨fun i=>P.vertex i.succ,fun _ _ h=>Fin.succ_injective _ (P.injective h),
        fun i=>P.step ⟨i.val+1,by have h:=i.isLt;omega⟩⟩
    obtain ⟨w,amount,vertices⟩ := ih tail
    have first : H.Adj (P.vertex ⟨0,by omega⟩) (P.vertex ⟨1,by omega⟩) :=
      P.step ⟨0,by omega⟩
    refine ⟨Walk.cons first w,?_,?_⟩
    · change w.length+1=q+1
      exact congrArg (fun n : Nat=>n+1) amount
    conv_rhs => rw [List.ofFn_succ]
    rw [Walk.support_cons,vertices]
    rfl

private noncomputable def blockSupport {V : Type u} [Fintype V] {p threshold : Nat}
    {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    (D : EvenExteriorBlock.Block G P threshold) : Finset (Outside P) :=
  Finset.univ.image D.labels

private theorem card_block {V : Type u} [Fintype V] {p threshold : Nat}
    {G : SimpleGraph V} {P : Path G.Adj (p+1)} (D : EvenExteriorBlock.Block G P threshold) :
    (blockSupport D).card=D.order := by
  classical
  simp only [blockSupport,Finset.card_image_of_injective _ D.injective,Finset.card_univ,Fintype.card_fin]

private theorem safe_block {V : Type u} [Fintype V] {p threshold : Nat}
    {G : SimpleGraph V} {P : Path G.Adj (p+1)} (D : EvenExteriorBlock.Block G P threshold)
    (large : 5≤threshold) :
    C30EarAugment.SafeSupport (GraphPathComponents.outsideGraph G P) (blockSupport D) := by
  classical
  intro x hx y hy different
  obtain ⟨a,_,ax⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,by'⟩ := Finset.mem_image.mp hy
  have ne : a≠b := fun eq=>different (ax.symm.trans ((congrArg D.labels eq).trans by'))
  have ample : 5≤D.order := large.trans D.large
  have density : 4*(D.order-1)<2*D.graph.edgeCount :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4≤threshold-1 by omega)) D.dense
  obtain ⟨q,long,T,first,last⟩ :=
    C12RootedFour.rooted_in_dense_block ample D.graph D.connected density a b ne
  let H := GraphPathComponents.outsideGraph G P
  let Q : Path H.Adj (q+1) :=
    ⟨D.labels ∘ T.vertex,D.injective.comp T.injective,fun i=>(D.edges _ _).mp (T.step i)⟩
  obtain ⟨w,amount,support⟩ := walk_of_indexed Q
  have left : Q.vertex ⟨0,by omega⟩=x := (congrArg D.labels first).trans ax
  have right : Q.vertex ⟨q,by omega⟩=y := (congrArg D.labels last).trans by'
  refine ⟨w.copy left right,?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_copy,support]
    exact List.nodup_ofFn_ofInjective Q.injective
  · simpa only [Walk.length_copy,amount] using long
  intro z seen
  rw [Walk.support_copy,support,List.mem_ofFn] at seen
  obtain ⟨j,rfl⟩ := seen
  exact Finset.mem_image.mpr ⟨T.vertex j,Finset.mem_univ _,rfl⟩

private theorem external_neighbor {V : Type u} [Fintype V] {p threshold : Nat}
    {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    (D : EvenExteriorBlock.Block G P threshold) (size : D.order=threshold)
    (high : ∀ i,threshold≤outsideContacts P (D.labels i).val) :
    ∀ v∈blockSupport D, ∃ z,z∉blockSupport D ∧ (GraphPathComponents.outsideGraph G P).Adj v z := by
  classical
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  let H := GraphPathComponents.outsideGraph G P
  let B := blockSupport D
  by_contra missing
  have all (z : Outside P) (edge : H.Adj (D.labels i) z) : z∈B := by
    by_contra off
    exact missing ⟨z,off,edge⟩
  let restrict (z : {z : Outside P // H.Adj (D.labels i) z}) : ↥(B.erase (D.labels i)) :=
    ⟨z.val,Finset.mem_erase.mpr ⟨z.property.ne',all z.val z.property⟩⟩
  have count := Fintype.card_le_of_injective restrict (fun _ _ e=>Subtype.ext (congrArg (fun v : ↥(B.erase (D.labels i))=>v.val) e))
  have bound : threshold≤(B.erase (D.labels i)).card := by
    have source : threshold≤Fintype.card {z : Outside P // H.Adj (D.labels i) z} := high i
    rw [Fintype.card_coe] at count
    exact source.trans count
  rw [Finset.card_erase_of_mem (show D.labels i∈B from hv),card_block D,size] at bound
  have positive : 0<threshold := by
    have h := Finset.card_pos.mpr ⟨_,hv⟩
    rw [card_block D,size] at h
    exact h
  omega

private theorem lift_safe {V : Type u} [Fintype V] {p : Nat}
    {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    (S : Finset (Outside P)) (safe : C30EarAugment.SafeSupport (GraphPathComponents.outsideGraph G P) S) :
    C30EarAugment.SafeSupport G (S.image Subtype.val) := by
  classical
  intro x hx y hy different
  obtain ⟨a,ha,ax⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,by'⟩ := Finset.mem_image.mp hy
  have ne : a≠b := fun equal=>different (ax.symm.trans ((congrArg Subtype.val equal).trans by'))
  obtain ⟨w,simple,long,inside⟩ := safe a ha b hb ne
  let forget : GraphPathComponents.outsideGraph G P →g G := ⟨Subtype.val,fun h=>h⟩
  let T := (w.map forget).copy ax by'
  refine ⟨T,?_,?_,?_⟩
  · change ((w.map forget).copy ax by').IsPath
    rw [Walk.isPath_def,Walk.support_copy]
    exact ((Walk.isPath_map_iff_of_injective (f:=forget) Subtype.val_injective).mpr simple).support_nodup
  · simpa only [T,Walk.length_copy,Walk.length_map] using long
  intro z visit
  change z∈((w.map forget).copy ax by').support at visit
  rw [Walk.support_copy,Walk.support_map] at visit
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp visit
  exact Finset.mem_image.mpr ⟨u,inside u hu,eq⟩

theorem ready {V : Type u} [Fintype V] {p threshold arrivals δ stock : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (D : EvenExteriorBlock.Block G P threshold)
    (large : 5≤threshold) (arrivalsFit : arrivals≤threshold+1)
    (high : ∀ i,threshold≤outsideContacts P (D.labels i).val)
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (stockFit : stock+4≤δ) (roof : p≤9) (strong : 8≤δ)
    (budget : Fintype.card V < p+1+threshold+threshold*stock) :
    ∃ S : Finset V, arrivals≤S.card ∧ (∀ k,P.vertex k∉S) ∧ C30EarAugment.SafeSupport G S := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  have package (B : Finset (Outside P)) (enough : arrivals≤B.card) (safe : C30EarAugment.SafeSupport H B) :
      ∃ S : Finset V,arrivals≤S.card ∧ (∀ k,P.vertex k∉S) ∧ C30EarAugment.SafeSupport G S := by
    refine ⟨B.image Subtype.val,?_,?_,lift_safe B safe⟩
    · rwa [Finset.card_image_of_injective _ Subtype.val_injective]
    intro k hit
    obtain ⟨v,_,same⟩ := Finset.mem_image.mp hit
    exact v.property k same.symm
  have original := safe_block D large
  by_cases enough : arrivals≤D.order
  · exact package (blockSupport D) (by rwa [card_block D]) original
  have size : D.order=threshold := by have h:=D.large;omega
  have inside : ∀ v,2≤degree H.Adj v := by
    intro v
    have split := degree_split P v.val
    have small := BicycleLengthBound.contacts_sparse G P absent v.val v.property
    have minV := minimum v.val
    change 2≤outsideContacts P v.val
    omega
  have paired (x y : Outside P) (edge : H.Adj x y) :
      stock≤max (degree H.Adj x) (degree H.Adj y) := by
    have e : G.Adj x.val y.val := edge
    let Q : Path G.Adj (1+1) := Erdos556.IndexedPaths.ofList [x.val,y.val]
      ⟨by simp [G.ne_of_adj e],.cons e (.single _)⟩ rfl
    have apart (a : Fin (p+1)) (b : Fin 2) : P.vertex a≠Q.vertex b := by
      fin_cases b
      · exact x.property a
      exact y.property a
    have sparse := CroppedUnorderedGapBudget.selected_injective G P Q apart absent id (fun _ _ h=>h)
    have enum : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
    rw [enum,Finset.sum_insert (by decide),Finset.sum_singleton] at sparse
    change PathDoubleSweep.contacts P x.val+PathDoubleSweep.contacts P y.val+(p+1+1)/(2+1)≤p+1+1 at sparse
    have sx := degree_split P x.val
    have sy := degree_split P y.val
    have dx := minimum x.val
    have dy := minimum y.val
    change stock≤max (outsideContacts P x.val) (outsideContacts P y.val)
    omega
  have countOutside := card_outside P
  obtain ⟨S,_,increased,safe⟩ :=
    C12Ear.augment_small_block H (blockSupport D) original inside paired (external_neighbor D size high)
      (by rw [card_block D,size];omega)
  rw [card_block D,size] at increased
  exact package S (arrivalsFit.trans increased) safe

theorem route {V : Type u} [Fintype V] {p δ k : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<k → (G.induce Dᶜ).Connected)
    (links : 6≤k) (dense : Fintype.card V+1≤4*δ) (stock : 8≤δ)
    (long : 6≤p) (roof : p≤9) :
    (∃ i j : Fin (p+1),i.val+5=j.val ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) := by
  rcases C30ExteriorRecruit.recruit (threshold:=5) G minimum (by decide) P (by omega) absent with
    ⟨D,high⟩|small
  · obtain ⟨S,covered,apart,safe⟩ :=
      ready (arrivals:=6) (stock:=δ-4) G P D (by decide) (by decide) high minimum absent
        (by omega) roof stock (by omega)
    exact Or.inl (C16DepartureSeven.route_from_safe_support G
      (fun S h=>network S (h.trans_le links)) P S apart safe covered (by omega) (by omega))
  exact Or.inr small

#print axioms route
end Erdos556External.C12DepartureFive
