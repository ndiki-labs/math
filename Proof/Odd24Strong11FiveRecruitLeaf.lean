module
public meta import Lean.PrivateName
import all Odd27Strong13FiveLeafAudit
import all CroppedUnorderedGapBudget
import all Even21FiveRecruitLeaf
import all Even21StrongFiveLineCharge
import all Odd24Strong11OrdinaryFarNeighbor
import all Odd35LowData
import all Odd35LocalAccounting

namespace Erdos556External.Odd24Strong11FiveRecruitLeaf
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open Odd35LowData (sameEdge)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

open Even21FiveRecruitLeaf (Listed leafPlans)

macro "fiveLeafPrior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even21FiveRecruitLeaf name.getId.eraseMacroScopes))

local notation "leafKnown" => (fiveLeafPrior% Erdos556External.Even21FiveRecruitLeaf.known)
local notation "leafContact" => (fiveLeafPrior% Erdos556External.Even21FiveRecruitLeaf.withContact)
local notation "leafRow" => (fiveLeafPrior% Erdos556External.Even21FiveRecruitLeaf.row)
local notation "leafGain" => (fiveLeafPrior% Erdos556External.Even21FiveRecruitLeaf.gain)
local notation "leafValid" => (fiveLeafPrior% Erdos556External.Even21FiveRecruitLeaf.Valid)

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (stock : 31≤δ) (long : 14≤p) (roof : p≤46) (P : Path G.Adj (p+1)) (Q : Path G.Adj 6)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (pattern : Listed (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ i j : Fin 6,i<j → j.val ≤ i.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  obtain ⟨D,listed,maskEq⟩ := List.any_eq_true.mp pattern
  have exactMask : D.omitted=Odd36FiveDetourMissing.missing G Q := of_decide_eq_true maskEq
  have verified : (leafPlans.all fun D=>decide (leafValid D))=true := Odd27Strong13FiveLeafChecks.audit
  obtain ⟨rowsInj,inside,short,walk,pairs⟩ := of_decide_eq_true (List.all_eq_true.mp verified D listed)
  let Z := Exterior P Q apart
  obtain ⟨z,anchor⟩ := Odd24Strong11OrdinaryFarNeighbor.exists_exterior G minimum stock roof (by decide)
    P Q apart standard D.anchor
  let label : Fin 7→V := Fin.append Q.vertex (fun _ : Fin 1=>z.val.val)
  have onCore (i : Fin 6) : label (Fin.castAdd 1 i)=Q.vertex i := by simp [label]
  have atLeaf (i : Fin 1) : label (Fin.natAdd 6 i)=z.val.val := by simp [label]
  have first : label 0=Q.vertex 0 := onCore 0
  have last : label 5=Q.vertex 5 := onCore 5
  have leaf : label 6=z.val.val := atLeaf 0
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=6) (n:=1) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=6) (n:=1) ?_ ?_ j
      · intro d eq
        rw [onCore,onCore] at eq
        exact congrArg (Fin.castAdd 1) (Q.injective eq)
      intro d eq
      rw [onCore,atLeaf] at eq
      exact (z.property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=6) (n:=1) ?_ ?_ j
    · intro d eq
      rw [atLeaf,onCore] at eq
      exact (z.property d (Subtype.ext eq.symm)).elim
    intro d _
    exact congrArg (Fin.natAdd 6) (Subsingleton.elim a d)
  have away (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠label j := by
    refine Fin.addCases (m:=6) (n:=1) ?_ ?_ j
    · intro d
      rw [onCore]
      exact apart i d
    intro d
    rw [atLeaf]
    exact z.val.property i
  have restrictBase (i : Fin 7) (h : i.val<6) : label i=Q.vertex ⟨i.val,h⟩ := by
    have eq : Fin.castAdd 1 (⟨i.val,h⟩ : Fin 6)=i := Fin.ext rfl
    simpa only [eq] using onCore ⟨i.val,h⟩
  have knownSound (i j : Fin 7) (hit : leafKnown D i j) : G.Adj (label i) (label j) := by
    change (if h : i.val<6 ∧ j.val<6 then Odd34FiveGraph.graph D.omitted ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
      else sameEdge i j (Fin.castAdd 1 D.anchor) 6=true) at hit
    split at hit
    · rename_i h
      rw [restrictBase i h.1,restrictBase j h.2]
      rw [exactMask] at hit
      exact (Odd34FiveGraph.graph_agrees G Q _ _).mp hit
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [onCore,leaf]
      exact anchor
    rw [onCore,leaf]
    exact anchor.symm
  let W := {w : Z // w≠z}
  let A (i : Fin 5) : Outside P := ⟨label (leafRow D i),fun j=>away j _⟩
  let line (i : Fin 5) (w : W) := G.Adj (A i).val w.val.val.val
  have prevents (i j : Fin 5) (_order : i<j) (w : W)
      (route : Detour (q:=5) (some (0:Fin 7)) (some 5) (leafGain D (leafRow D i) (leafRow D j))
        (leafContact D (leafRow D i) (leafRow D j)))
      (iw : line i w) (jw : line j w) : False := by
    let withExtra (a : Option (Fin 7)) : V := a.elim w.val.val.val label
    have avoids (a : Fin 7) : label a≠w.val.val.val := by
      refine Fin.addCases (m:=6) (n:=1) ?_ ?_ a
      · intro d
        rw [onCore]
        intro eq
        exact w.val.property d (Subtype.ext eq)
      intro d
      rw [atLeaf]
      intro eq
      exact w.property (Subtype.ext (Subtype.ext eq.symm))
    have named : Function.Injective withExtra := by
      intro a b eq
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b => exact (avoids b eq.symm).elim
      | some a =>
        cases b with
        | none => exact (avoids a eq).elim
        | some b => exact congrArg some (once eq)
    have safe (i : Fin (p+1)) (a : Option (Fin 7)) : P.vertex i≠withExtra a := by
      cases a with
      | none => exact w.val.val.property i
      | some a => exact away i a
    apply detour
    refine Odd35LocalRoute.extend G P Q withExtra named safe (some 0) (some 5) first last
      _ _ route ?_
    intro a b hit
    cases a <;> cases b
    · exact hit.elim
    · rcases hit with rfl|rfl
      · exact iw.symm
      exact jw.symm
    · rcases hit with rfl|rfl
      · exact iw
      exact jw
    exact knownSound _ _ hit
  have repeated (i j : Fin 5) (ij : i<j) (w t : W)
      (iw : line i w) (jw : line j w) (it : line i t) (jt : line j t) : w=t := by
    rcases pairs i j ij with ⟨coreJ,gap⟩|route
    · have sorted : (leafRow D i).val<(leafRow D j).val := rowsInj ij
      have coreI : (leafRow D i).val<6 := by omega
      dsimp only [line] at iw jw it jt
      rw [show (A i).val=Q.vertex ⟨(leafRow D i).val,coreI⟩ from restrictBase _ coreI] at iw it
      rw [show (A j).val=Q.vertex ⟨(leafRow D j).val,coreJ⟩ from restrictBase _ coreJ] at jw jt
      exact Subtype.ext (noRepeat ⟨(leafRow D i).val,coreI⟩ ⟨(leafRow D j).val,coreJ⟩ sorted gap w.val t.val iw jw it jt)
    exact (prevents i j ij w route iw jw).elim
  have outer := Even21StrongFiveLineCharge.score line repeated
  let n := D.carrier.length-1
  have size : D.carrier.length=n+1 := by
    obtain ⟨i,_⟩ := List.mem_iff_get.mp (inside 0)
    have := i.isLt
    dsimp [n]
    omega
  obtain ⟨T,tags⟩ := Odd35LocalRoute.carrier G label once 0 D.carrier (leafKnown D) walk knownSound n size
  have atCarrier (i : Fin 5) : ∃ j : Fin (n+1),T.vertex j=(A i).val := by
    obtain ⟨j,position⟩ := List.mem_iff_get.mp (inside i)
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [tags]
    change label (atIndex 0 D.carrier j.val)=label (leafRow D i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos D.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using position
  choose embed positions using atCarrier
  have injective : Function.Injective embed := by
    intro i j eq
    exact rowsInj.injective (once ((positions i).symm.trans ((congrArg T.vertex eq).trans (positions j))))
  have disjoint (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [tags]
    exact away i _
  have payP := CroppedUnorderedGapBudget.selected_injective G P T disjoint standard embed injective
  simp only [positions] at payP
  have width : 5≤n+1 := by
    have bound := Fintype.card_le_of_injective embed injective
    simpa only [Fintype.card_fin] using bound
  have saving : 3≤(p+n+1)/6 := by omega
  have capQ (i : Fin 5) : contacts Q (A i).val≤5 := by
    have capCore (j : Fin 6) : contacts Q (label (Fin.castAdd 1 j))≤5 := by
      rw [onCore]
      exact contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
    have capLeaf (j : Fin 1) : contacts Q (label (Fin.natAdd 6 j))≤5 := by
      rw [atLeaf]
      have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour) z.val z.property
      change 2*contacts Q z.val.val≤7 at sparse
      omega
    change contacts Q (label (leafRow D i))≤5
    exact Fin.addCases (m:=6) (n:=1) (motive:=fun j=>contacts Q (label j)≤5) capCore capLeaf (leafRow D i)
  have payQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>capQ i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at payQ
  let count (i : Fin 5) := Fintype.card {w : W // line i w}
  have capZ (i : Fin 5) : Fintype.card {w : Z // G.Adj (A i).val w.val.val}≤count i+1 := by
    let f (w : {w : Z // G.Adj (A i).val w.val.val}) : {w : W // line i w} ⊕ Unit :=
      if h : w.val=z then .inr () else .inl ⟨⟨w.val,h⟩,w.property⟩
    have inj : Function.Injective f := by
      intro a b eq
      by_cases ha : a.val=z <;> by_cases hb : b.val=z
      · exact Subtype.ext (ha.trans hb.symm)
      · simp [f,ha,hb] at eq
      · simp [f,ha,hb] at eq
      simp only [f,dite_eq_right ha,dite_eq_right hb,Sum.inl.injEq] at eq
      exact Subtype.ext (congrArg (fun w : {w : W // line i w}=>w.val.val) eq)
    simpa only [Fintype.card_sum,Fintype.card_unit] using Fintype.card_le_of_injective f inj
  have one (i : Fin 5) : δ≤contacts P (A i).val+contacts Q (A i).val+(count i+1) := by
    have pay := minimum (A i).val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart (A i),
      exterior_rows G P Q apart (fun _=>A i) 0] at pay
    exact pay.trans (Nat.add_le_add_left (capZ i) _)
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have order := split_order G P Q apart
  change Fintype.card V=p+7+Fintype.card Z at order
  let inject : W ⊕ Unit → Z := Sum.elim Subtype.val (fun _=>z)
  have onceOutside : Function.Injective inject := by
    rintro (a|⟨⟩) (b|⟨⟩) equal
    · exact congrArg Sum.inl (Subtype.ext equal)
    · exact (a.property equal).elim
    · exact (b.property equal.symm).elim
    · rfl
  have outerCap : Fintype.card W+1≤Fintype.card Z := by
    simpa only [Fintype.card_sum,Fintype.card_unit] using Fintype.card_le_of_injective inject onceOutside
  change (∑ i,count i)≤Fintype.card W+10 at outer
  omega

#print axioms exclude
end Erdos556External.Odd24Strong11FiveRecruitLeaf
