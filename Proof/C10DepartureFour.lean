module
import all C10Safe
import all C10Ear
import all C16DepartureSeven
import all CroppedUnorderedGapBudget
import all C30SafeSupportRoutes
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.C10DepartureFour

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

theorem route {V : Type u} [Fintype V] {p δ k : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (minimum : ∀ v,δ≤degree G.Adj v) (absent : ¬Extends P)
    (network : ∀ D : Set V,D.ncard<k → (G.induce Dᶜ).Connected)
    (links : 5≤k) (dense : Fintype.card V+1≤4*δ) (stock : 6≤δ)
    (long : 4≤p) (roof : p≤7) :
    (∃ i j : Fin (p+1),i.val+4=j.val ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
      G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {z : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v z}≤2) := by
  classical
  rcases C38ExteriorThreshold5.high_core_or_small_components (threshold:=4)
      G minimum P (by omega) absent with ⟨present,minimumHigh⟩|components
  case inr => exact Or.inr components
  left
  let H := GraphPathComponents.outsideGraph G P
  let X := EvenExteriorThreshold.High P 4
  let K := H.induce X
  have : Nonempty ↥X := present
  obtain ⟨A,large,closed,two⟩ := C10Terminal.terminal K minimumHigh
  let B : Finset (Outside P) := A.image Subtype.val
  have sizeB : B.card=A.card := Finset.card_image_of_injective _ Subtype.val_injective
  have original : C30EarAugment.SafeSupport H B := by
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    let r : ↥A := ⟨a,ha⟩
    let s : ↥A := ⟨b,hb⟩
    let forget (i : ↥A) : Outside P := i.val.val
    have diff : r≠s := fun h=>ne (congrArg forget h)
    obtain ⟨q,qlong,T,first,last⟩ := C10Safe.rooted K A large closed two minimumHigh r s diff
    have inject : Function.Injective forget := fun _ _ e=>Subtype.ext (Subtype.ext e)
    let Q : Path H.Adj (q+1) :=
      ⟨forget ∘ T.vertex,inject.comp T.injective,fun i=>T.step i⟩
    obtain ⟨w,amount,support⟩ := walk_of_indexed Q
    have start : Q.vertex ⟨0,by omega⟩=a.val := congrArg forget first
    have finish : Q.vertex ⟨q,by omega⟩=b.val := congrArg forget last
    refine ⟨w.copy start finish,?_,?_,?_⟩
    · rw [Walk.isPath_def,Walk.support_copy,support]
      exact List.nodup_ofFn_ofInjective Q.injective
    · simpa only [Walk.length_copy,amount] using qlong
    intro z seen
    rw [Walk.support_copy,support,List.mem_ofFn] at seen
    obtain ⟨i,rfl⟩ := seen
    exact Finset.mem_image.mpr ⟨(T.vertex i).val,(T.vertex i).property,rfl⟩
  suffices supplied : ∃ S : Finset (Outside P),5≤S.card ∧ C30EarAugment.SafeSupport H S by
    obtain ⟨S,many,safe⟩ := supplied
    have lifted := lift_safe S safe
    refine C16DepartureSeven.route_from_safe_support G
      (fun D h=>network D (h.trans_le links)) P (S.image Subtype.val) ?_ lifted ?_ long (by omega)
    · intro i hit
      obtain ⟨v,_,eq⟩ := Finset.mem_image.mp hit
      exact v.property i eq.symm
    rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  by_cases enough : 5≤B.card
  · exact ⟨B,enough,original⟩
  have size : B.card=4 := by omega
  have leaves (v : Outside P) (hv : v∈B) : ∃ z,z∉B ∧ H.Adj v z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    by_contra missing
    have all (z : Outside P) (edge : H.Adj i.val z) : z∈B := by
      by_contra off
      exact missing ⟨z,off,edge⟩
    let restrict (z : {z : Outside P // H.Adj i.val z}) : ↥(B.erase i.val) :=
      ⟨z.val,Finset.mem_erase.mpr ⟨z.property.ne',all z.val z.property⟩⟩
    have count := Fintype.card_le_of_injective restrict (fun _ _ e=>Subtype.ext
      (congrArg (fun v : ↥(B.erase i.val)=>v.val) e))
    have source : 4≤Fintype.card {z : Outside P // H.Adj i.val z} := i.property
    have bound := source.trans count
    rw [Fintype.card_coe,Finset.card_erase_of_mem hv,size] at bound
    omega
  have inside : ∀ v,2≤degree H.Adj v := by
    intro v
    have split := degree_split P v.val
    have small := BicycleLengthBound.contacts_sparse G P absent v.val v.property
    have minV := minimum v.val
    change 2≤outsideContacts P v.val
    omega
  have paired (x y : Outside P) (edge : H.Adj x y) :
      3≤max (degree H.Adj x) (degree H.Adj y) := by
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
    change 3≤max (outsideContacts P x.val) (outsideContacts P y.val)
    omega
  have triple (x y z : Outside P) (ne : x≠z) (xy : H.Adj x y) (yz : H.Adj y z) :
      δ-2≤max (max (degree H.Adj x) (degree H.Adj y)) (degree H.Adj z) := by
    have e : G.Adj x.val y.val := xy
    have g : G.Adj y.val z.val := yz
    have xz : x.val≠z.val := fun same=>ne (Subtype.ext same)
    let Q : Path G.Adj (2+1) := Erdos556.IndexedPaths.ofList [x.val,y.val,z.val]
      ⟨by simp [G.ne_of_adj e,G.ne_of_adj g,xz],.cons e (.cons g (.single _))⟩ rfl
    have apart (a : Fin (p+1)) (b : Fin 3) : P.vertex a≠Q.vertex b := by
      fin_cases b
      · exact x.property a
      · exact y.property a
      exact z.property a
    have sparse := CroppedUnorderedGapBudget.selected_injective G P Q apart absent id (fun _ _ h=>h)
    have enum : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide +kernel
    rw [enum,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton,
      ← Nat.add_assoc] at sparse
    change PathDoubleSweep.contacts P x.val+PathDoubleSweep.contacts P y.val+
      PathDoubleSweep.contacts P z.val+(p+2+1)/(3+1)≤p+2+1 at sparse
    have sx := degree_split P x.val
    have sy := degree_split P y.val
    have sz := degree_split P z.val
    have dx := minimum x.val
    have dy := minimum y.val
    have dz := minimum z.val
    change δ-2≤max (max (outsideContacts P x.val) (outsideContacts P y.val)) (outsideContacts P z.val)
    omega
  have countOutside := card_outside P
  obtain ⟨S,_,increased,safe⟩ :=
    C10Ear.augment_small_block (stock:=δ-2) H B original inside paired triple leaves (by rw [size];omega)
  exact ⟨S,by omega,safe⟩

#print axioms route
end Erdos556External.C10DepartureFour
