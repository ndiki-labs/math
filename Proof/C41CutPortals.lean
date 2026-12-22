module
public meta import Lean.PrivateName
import all C43CutPortals
import all C41PackedPath
import all C41ShoreBackbone

namespace Erdos556External.C41CutPortals

open Erdos556 SimpleGraph RamseyC9 Finset SeparatorGeometry EvenSeparatorInsertion
open scoped Classical BigOperators
universe u
set_option autoImplicit false

macro "c43BadPorts%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C43CutPortals `Erdos556External.C43CutPortals.bad))
macro "c43CountBadPorts%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C43CutPortals `Erdos556External.C43CutPortals.count_bad))
macro "c43TwoContacts%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C43CutPortals `Erdos556External.C43CutPortals.links))

theorem pack {V : Type u} [Fintype V] (G : SimpleGraph V) (D : Set V)
    (B : (G.induce Dᶜ).ConnectedComponent)
    (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    {n δ h tracks bound : Nat} (ambient : Graph n) (A S : Finset (Fin n)) (φ : D ↪ Fin n)
    (onS : ∀ x,φ x∈S) (stock : 2≤A.card)
    (budget : (∑ x∈S,(missed ambient A x).card)≤h) (upperB : Nat.card B≤bound)
    (minimum : ∀ x : B,δ≤@TwoPathExtension.degree B (Fintype.ofFinite B) B.toSimpleGraph.Adj x)
    (positive : 0<tracks) (start : tracks+tracks≤δ+1)
    (room : tracks+tracks+h/(A.card-1)≤D.ncard) :
    C43CutPortals.Portal B ambient A φ tracks (tracks+(bound-(tracks+tracks))/tracks) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let : Fintype D := Fintype.ofFinite D
  let eB : B ↪ V := ⟨fun x => x.val.val,Subtype.val_injective.comp Subtype.val_injective⟩
  let eD : D ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let Bset := (univ : Finset B).map eB
  let Dset := (univ : Finset D).map eD
  let omitted := c43BadPorts% ambient A φ
  let bad := omitted.map eD
  have undef : (Dset : Set V)=D := by
    ext v
    constructor
    · intro member
      obtain ⟨x,_,rfl⟩ := mem_map.mp member
      exact x.property
    intro hv
    exact mem_map.mpr ⟨⟨v,hv⟩,mem_univ _,rfl⟩
  have size : Dset.card=D.ncard := by rw [←undef,Set.ncard_coe_finset]
  have nB : Bset.card=Nat.card B := by simp [Bset,Nat.card_eq_fintype_card]
  have occupied : Disjoint Bset Dset := by
    apply Finset.disjoint_left.mpr
    intro z hz hd
    obtain ⟨b,_,rfl⟩ := mem_map.mp hz
    have here : eB b∈(Dset : Set V) := hd
    rw [undef] at here
    exact b.val.property here
  have subset : bad⊆Dset := Finset.map_subset_map.mpr (subset_univ _)
  have few : bad.card≤h/(A.card-1) := by
    rw [show bad=omitted.map eD from rfl,Finset.card_map]
    exact c43CountBadPorts% ambient A S φ onS stock budget
  have stays (u : V) (hu : u∈Bset) (v : V) (edge : G.Adj u v) (hv : v∉Dset) : v∈Bset := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp hu
    have dv : v∉D := by
      intro onD
      apply hv
      change v∈(Dset : Set V)
      rwa [undef]
    have moved : (G.induce Dᶜ).Adj b.val ⟨v,dv⟩ := edge
    exact mem_map.mpr ⟨⟨⟨v,dv⟩,(B.mem_supp_congr_adj moved).1 b.property⟩,mem_univ _,rfl⟩
  obtain ⟨someB⟩ := B.connected_toSimpleGraph.nonempty
  have nonempty : Bset.Nonempty := ⟨eB someB,mem_map_of_mem _ (mem_univ _)⟩
  have boundDegree (w : V) (hw : w∈Bset) : tracks+tracks-1≤(Bset.filter (G.Adj w)).card := by
    obtain ⟨z,_,rfl⟩ := mem_map.mp hw
    let f : {b : B // B.toSimpleGraph.Adj z b} → ↥(Bset.filter (G.Adj (eB z))) :=
      fun x => ⟨eB x.val,mem_filter.mpr ⟨mem_map_of_mem _ (mem_univ _),x.property⟩⟩
    have injective : Function.Injective f := by
      intro a b eq
      have same : eB a.val=eB b.val := congrArg (fun z : ↥(Bset.filter (G.Adj (eB z))) => z.val) eq
      exact Subtype.ext (eB.injective same)
    have upper := Fintype.card_le_of_injective f injective
    rw [Fintype.card_coe] at upper
    change TwoPathExtension.degree B.toSimpleGraph.Adj z≤(Bset.filter (G.Adj (eB z))).card at upper
    have lower := minimum z
    omega
  obtain ⟨x,y,P,simple,plen,inside⟩ := C41ShoreBackbone.exists_length Bset nonempty boundDegree
  obtain ⟨s,hs,t,ht,goodS,goodT,diff,u,v,Q,path,long,short,onB,su,tv⟩ :=
    C41PackedPath.between positive G Bset Dset bad occupied subset stays (by omega)
      (fun U small=>minimal U (by omega)) P simple (by omega) inside
  have sD : s∈D := by rw [←undef];exact hs
  have tD : t∈D := by rw [←undef];exact ht
  let p : D := ⟨s,sD⟩
  let q : D := ⟨t,tD⟩
  have pGood : p∉omitted := fun hit => goodS (mem_map_of_mem eD hit)
  have qGood : q∉omitted := fun hit => goodT (mem_map_of_mem eD hit)
  let K := Q.length
  have tag (w : V) (hw : w∈Bset) : ∃ z : B,eB z=w := by
    obtain ⟨z,_,eq⟩ := mem_map.mp hw
    exact ⟨z,eq⟩
  let lift (i : Fin (K+1)) : B := Classical.choose (tag _ (onB _ (Q.getVert_mem_support i.val)))
  have liftEq (i : Fin (K+1)) : eB (lift i)=Q.getVert i.val := Classical.choose_spec
    (tag _ (onB _ (Q.getVert_mem_support i.val)))
  let i0 : Fin (K+1) := ⟨0,by omega⟩
  let iK : Fin (K+1) := ⟨K,by omega⟩
  let W : ComponentPath B.toSimpleGraph K (lift i0) (lift iK) := {
    path := {
      vertex := lift
      injective := by
        intro i j eq
        have hit := congrArg eB eq
        rw [liftEq,liftEq] at hit
        exact Fin.ext (path.getVert_injOn (by change i.val≤Q.length;have:=i.isLt;omega)
          (by change j.val≤Q.length;have:=j.isLt;omega) hit)
      step := by
        intro i
        change G.Adj (eB (lift i.castSucc)) (eB (lift i.succ))
        rw [liftEq,liftEq]
        exact Q.adj_getVert_succ (i:=i.val) (by have:=i.isLt;omega) }
    starts := rfl
    ends := rfl }
  refine ⟨p,q,lift i0,lift iK,fun eq => diff (congrArg Subtype.val eq),?_,?_,
    c43TwoContacts% ambient A φ q p qGood pGood,K,long,?_,⟨W⟩⟩
  · change G.Adj s (eB (lift i0))
    rw [liftEq,show i0.val=0 from rfl,Q.getVert_zero]
    exact su
  · change G.Adj t (eB (lift iK))
    rw [liftEq,show iK.val=Q.length from rfl,Q.getVert_length]
    exact tv
  exact short.trans (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.sub_le_sub_right (nB ▸ upperB) _)) _)

#print axioms pack
end Erdos556External.C41CutPortals
