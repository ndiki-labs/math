module
public meta import Lean.PrivateName
import all Odd28StrongSixLeafAudit
import all Odd36SixDetourMissing
import all Even21FiveLineCharge7
import all CroppedUnorderedGapBudget
import all Odd29SixRecruitLeaf9
import all C38OrdinaryFarNeighbor
import all Odd35LowData
import all Odd35LocalAccounting
import all Odd29SixDetourStock9
import all C38FiveLineCharge
import all FourRowNoDoubleFan
import all Odd36SixDetourScore
import all Even20SixFanMechanics6
import all Even20SixFanSearch6
import all C38FanProofs
import all Odd34FanWitness
import all Even20FanPaired
import all Even20SixFanCertificate6

/- C38SixRecruitLeaf -/

namespace Erdos556External.C38SixRecruitLeaf
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open Odd35LowData (sameEdge)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

open Odd29SixRecruitLeaf9 (Plan Listed leafPlans)

private def graph (M : Finset (Fin 16)) (i j : Fin 7) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i≠j ∧ ∃ e : Fin 16,e∉M ∧ Odd39TripleFanOrders.edge e=s(i,j))

private instance (M : Finset (Fin 16)) (i j : Fin 7) : Decidable (graph M i j) := by
  unfold graph
  infer_instance

private theorem graph_sound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (i j : Fin 7) (edge : graph (Odd36SixDetourMissing.missing G Q) i j) :
    G.Adj (Q.vertex i) (Q.vertex j) := by
  rcases edge with next|prior|⟨ne,e,free,same⟩
  · let k : Fin 6 := ⟨i.val,by have h:=j.isLt;omega⟩
    have left : k.castSucc=i := Fin.ext rfl
    have right : k.succ=j := Fin.ext next
    rw [←left,←right]
    exact Q.step k
  · let k : Fin 6 := ⟨j.val,by have h:=i.isLt;omega⟩
    have left : k.castSucc=j := Fin.ext rfl
    have right : k.succ=i := Fin.ext prior
    rw [←right,←left]
    exact (Q.step k).symm
  exact Odd37SixDetourMissing.physical G Q free ne same

private def known (D : Plan) (i j : Fin 8) : Prop :=
  if h : i.val<7 ∧ j.val<7 then graph D.omitted ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
  else sameEdge i j (Fin.castAdd 1 D.anchor) 7=true

private instance (D : Plan) (i j : Fin 8) : Decidable (known D i j) := by
  unfold known
  split <;> infer_instance

private def withContact (D : Plan) (x y : Fin 8) : Option (Fin 8)→Option (Fin 8)→Prop
  | some a,some b => known D a b
  | none,some a | some a,none => a=x ∨ a=y
  | none,none => False

private instance (D : Plan) (x y : Fin 8) (i j : Option (Fin 8)) : Decidable (withContact D x y i j) := by
  cases i <;> cases j <;> unfold withContact <;> infer_instance

private def row (D : Plan) (i : Fin 5) : Fin 8 := D.rows[i.val]?.getD 0

private def gain (D : Plan) (i j : Fin 8) : List (Option (Fin 8)) :=
  ((D.gains.find? fun r=>sameEdge i j r.1.1 r.1.2).map Prod.snd).getD []

private def PairValid (D : Plan) (i j : Fin 5) : Prop :=
  ((row D j).val<7 ∧ (row D j).val≤(row D i).val+3) ∨
  Detour (q:=6) (some (0:Fin 8)) (some 6) (gain D (row D i) (row D j))
    (withContact D (row D i) (row D j))

private instance (D : Plan) (i j : Fin 5) : Decidable (PairValid D i j) := by
  unfold PairValid
  infer_instance

private def Valid (D : Plan) : Prop :=
  StrictMono (row D) ∧ (∀ i,row D i∈D.carrier) ∧ D.carrier.length≤8 ∧
    Chain 0 D.carrier (known D) ∧ ∀ i j,i<j → PairValid D i j

private instance (D : Plan) : Decidable (Valid D) := by unfold Valid StrictMono; infer_instance


private def capOnQ (D : Plan) (i : Fin 8) : Nat :=
  if h : i.val<7 then 6-Odd36SixDetourPlans.holes D.omitted ⟨i.val,h⟩ else 4

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus)
    (floor : 27≤δ) (stock : 39≤δ+surplus) (long : 14≤p) (roof : p≤35) (P : Path G.Adj (p+1)) (Q : Path G.Adj 7)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (pattern : Listed (Odd36SixDetourMissing.missing G Q))
    (noRepeat : ∀ i j : Fin 7,i<j → j.val ≤ i.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  obtain ⟨D,listed,maskEq⟩ := List.any_eq_true.mp pattern
  have exactMask : D.omitted=Odd36SixDetourMissing.missing G Q := of_decide_eq_true maskEq
  have verified : (leafPlans.all fun D=>decide (Valid D))=true := Odd28StrongSixLeafData.audit
  obtain ⟨rowsInj,inside,short,walk,pairs⟩ := of_decide_eq_true (List.all_eq_true.mp verified D listed)
  let Z := Exterior P Q apart
  obtain ⟨z,anchor⟩ := C38OrdinaryFarNeighbor.exists_exterior G minimum (by omega) (by omega) (by decide)
    P Q apart standard ⟨Q.vertex D.anchor,fun i=>apart i D.anchor⟩
  let label : Fin 8→V := Fin.append Q.vertex (fun _ : Fin 1=>z.val.val)
  have onCore (i : Fin 7) : label (Fin.castAdd 1 i)=Q.vertex i := by simp [label]
  have atLeaf (i : Fin 1) : label (Fin.natAdd 7 i)=z.val.val := by simp [label]
  have first : label 0=Q.vertex 0 := onCore 0
  have last : label 6=Q.vertex 6 := onCore 6
  have leaf : label 7=z.val.val := atLeaf 0
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=7) (n:=1) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=7) (n:=1) ?_ ?_ j
      · intro d eq
        rw [onCore,onCore] at eq
        exact congrArg (Fin.castAdd 1) (Q.injective eq)
      intro d eq
      rw [onCore,atLeaf] at eq
      exact (z.property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=7) (n:=1) ?_ ?_ j
    · intro d eq
      rw [atLeaf,onCore] at eq
      exact (z.property d (Subtype.ext eq.symm)).elim
    intro d _
    exact congrArg (Fin.natAdd 7) (Subsingleton.elim a d)
  have away (i : Fin (p+1)) (j : Fin 8) : P.vertex i≠label j := by
    refine Fin.addCases (m:=7) (n:=1) ?_ ?_ j
    · intro d
      rw [onCore]
      exact apart i d
    intro d
    rw [atLeaf]
    exact z.val.property i
  have restrictBase (i : Fin 8) (h : i.val<7) : label i=Q.vertex ⟨i.val,h⟩ := by
    have eq : Fin.castAdd 1 (⟨i.val,h⟩ : Fin 7)=i := Fin.ext rfl
    simpa only [eq] using onCore ⟨i.val,h⟩
  have knownSound (i j : Fin 8) (hit : known D i j) : G.Adj (label i) (label j) := by
    unfold known at hit
    split at hit
    · rename_i h
      rw [restrictBase i h.1,restrictBase j h.2]
      rw [exactMask] at hit
      exact graph_sound G Q _ _ hit
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [onCore,leaf]
      exact anchor
    rw [onCore,leaf]
    exact anchor.symm
  let W := {w : Z // w≠z}
  let A (i : Fin 5) : Outside P := ⟨label (row D i),fun j=>away j _⟩
  let line (i : Fin 5) (w : W) := G.Adj (A i).val w.val.val.val
  have prevents (i j : Fin 5) (_order : i<j) (w : W)
      (route : Detour (q:=6) (some (0:Fin 8)) (some 6) (gain D (row D i) (row D j))
        (withContact D (row D i) (row D j)))
      (iw : line i w) (jw : line j w) : False := by
    let withExtra (a : Option (Fin 8)) : V := a.elim w.val.val.val label
    have avoids (a : Fin 8) : label a≠w.val.val.val := by
      refine Fin.addCases (m:=7) (n:=1) ?_ ?_ a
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
    have safe (i : Fin (p+1)) (a : Option (Fin 8)) : P.vertex i≠withExtra a := by
      cases a with
      | none => exact w.val.val.property i
      | some a => exact away i a
    apply detour
    refine Odd35LocalRoute.extend G P Q withExtra named safe (some 0) (some 6) first last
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
    · have sorted : (row D i).val<(row D j).val := rowsInj ij
      have coreI : (row D i).val<7 := by omega
      dsimp only [line] at iw jw it jt
      rw [show (A i).val=Q.vertex ⟨(row D i).val,coreI⟩ from restrictBase _ coreI] at iw it
      rw [show (A j).val=Q.vertex ⟨(row D j).val,coreJ⟩ from restrictBase _ coreJ] at jw jt
      exact Subtype.ext (noRepeat ⟨(row D i).val,coreI⟩ ⟨(row D j).val,coreJ⟩ sorted gap w.val t.val iw jw it jt)
    exact (prevents i j ij w route iw jw).elim
  have outer := Even21FiveLineCharge7.score line repeated
  let n := D.carrier.length-1
  have size : D.carrier.length=n+1 := by
    obtain ⟨i,_⟩ := List.mem_iff_get.mp (inside 0)
    have := i.isLt
    dsimp [n]
    omega
  obtain ⟨T,tags⟩ := Odd35LocalRoute.carrier G label once 0 D.carrier (known D) walk knownSound n size
  have atCarrier (i : Fin 5) : ∃ j : Fin (n+1),T.vertex j=(A i).val := by
    obtain ⟨j,position⟩ := List.mem_iff_get.mp (inside i)
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [tags]
    change label (atIndex 0 D.carrier j.val)=label (row D i)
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
  change _+(p+n+1)/6≤p+n+1 at payP
  have atLeast : 5≤n+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective embed injective
  have gap : 3≤(p+n+1)/6 := by omega
  have costVerified : (leafPlans.all fun D=>decide
      ((∑ i : Fin 5, capOnQ D (row D i))≤27))=true := by decide +kernel
  have cost : (∑ i : Fin 5,capOnQ D (row D i))≤27 :=
    of_decide_eq_true (List.all_eq_true.mp costVerified D listed)
  have onQ (i : Fin 8) : contacts Q (label i)≤capOnQ D i := by
    by_cases on : i.val<7
    · rw [capOnQ,dif_pos on,restrictBase i on]
      have d := Odd36SixDetourMissing.deficit G Q (⟨i.val,on⟩ : Fin 7)
      rw [←exactMask] at d
      omega
    have lastIndex : i=7 := Fin.ext (by have h:=i.isLt; change i.val=7; omega)
    subst i
    rw [capOnQ,dif_neg (by decide),leaf]
    have count := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour) z.val z.property
    change 2*contacts Q z.val.val≤8 at count
    omega
  have payQ : (∑ i : Fin 5,contacts Q (A i).val)≤27 :=
    (Finset.sum_le_sum (fun i _=>onQ (row D i))).trans cost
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
  change Fintype.card V=p+8+Fintype.card Z at order
  let addExcluded : W ⊕ Unit → Z := Sum.elim Subtype.val (fun _=>z)
  have onceOutside : Function.Injective addExcluded := by
    rintro (a|⟨⟩) (b|⟨⟩) equal
    · exact congrArg Sum.inl (Subtype.ext equal)
    · exact (a.property equal).elim
    · exact (b.property equal.symm).elim
    rfl
  have outerCap : Fintype.card W+1≤Fintype.card Z := by
    simpa only [Fintype.card_sum,Fintype.card_unit] using Fintype.card_le_of_injective addExcluded onceOutside
  change (∑ i,count i)≤Fintype.card W+10 at outer
  omega

#print axioms exclude
end Erdos556External.C38SixRecruitLeaf

/- C38SixDetourStock -/

namespace Erdos556External.C38SixDetourStock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36SixDetourPlans
open Odd29SixDetourStock9 (Allowed Screen)
open scoped BigOperators
set_option autoImplicit false
universe u

macro "c38SixStockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd29SixDetourStock9 name.getId))

theorem impossible {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (floor : 27≤δ) (stock : 39≤δ+surplus) (long : 14≤p) (roof : p≤35)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd37SixDetourMissing.missing G Q).card≤11) (screen : Screen (Odd37SixDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 7,Allowed h → ∀ i j : Fin 7,i<j →
      h.val ≤ i.val → j.val ≤ h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  have positive : 0∉Odd37SixDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  by_cases exception : Odd29SixRecruitLeaf9.Listed (Odd37SixDetourMissing.missing G Q)
  · apply C38SixRecruitLeaf.exclude G minimum margin six floor stock long roof P Q apart standard detour exception
    intro i j ordered near
    let h : Fin 7 := ⟨min i.val 3,by omega⟩
    have allowed : Allowed h := by change min i.val 3≤3; exact min_le_right ..
    have lower : h.val ≤ i.val := by change min i.val 3 ≤ i.val; exact min_le_left ..
    have upper : j.val ≤ h.val+3 := by change j.val ≤ min i.val 3+3; have t:=j.isLt; omega
    exact noRepeat h allowed i j ordered lower upper
  obtain ⟨D,valid,free⟩ := (c38SixStockFact% Erdos556External.Odd29SixDetourStock9.choose) (Odd37SixDetourMissing.missing G Q) positive small screen exception
  let row := (c38SixStockFact% Erdos556External.Odd29SixDetourStock9.StockPlan.row) D
  let plan := (c38SixStockFact% Erdos556External.Odd29SixDetourStock9.StockPlan.plan) D
  refine C38FiveLineCharge.impossible G minimum margin (q:=6) (by omega) long P Q apart standard
    row valid.1.injective ?_
  intro i j ordered z w zi zj wi wj
  have checked := valid.2 i j ordered
  change (match lookupRoute plan (row i) (row j) with
    | none => ∃ h : Fin 7,Allowed h ∧ h.val≤(row i).val ∧ (row j).val≤h.val+3
    | some route => OrderValid plan (row i) (row j) route) at checked
  cases rule : lookupRoute plan (row i) (row j) with
  | none =>
    rw [rule] at checked
    obtain ⟨h,allowed,first,last⟩ := checked
    exact noRepeat h allowed _ _ (valid.1 ordered) first last z w zi zj wi wj
  | some route =>
    rw [rule] at checked
    exact (detour (Odd36SixDetourRoutes.insert G P Q apart plan free checked z zi zj)).elim

#print axioms impossible
end Erdos556External.C38SixDetourStock

/- C38SixDetourRecruit -/

namespace Erdos556External.C38SixDetourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "oldSix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

private theorem sum_seven (f : Fin 7→Nat) :
    (∑ j : Fin 7,f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  have stock : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 7)∉({1,2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (1 : Fin 7)∉({2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7)∉({3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (3 : Fin 7)∉({4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (4 : Fin 7)∉({5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7)∉({6} : Finset (Fin 7))),Finset.sum_singleton]
  omega

theorem recruit {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (long : 14≤p) (floor : 27≤δ) (stock : 39≤δ+surplus) (roof : p≤35)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤6,Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A (h : Nat) (room : h+3≤6) := firstRows T h room
  let row (h : Nat) (room : h+3≤6) (r : Fin 4) (z : Z) := G.Adj (A h room r).val z.val.val
  let count (h : Nat) (room : h+3≤6) (r : Fin 4) := Fintype.card {z // row h room r z}
  let score (h : Nat) (room : h+3≤6) := fourSum (count h room)
  let u (i : Fin 7) := contacts P (Q.vertex i)
  let v (i : Fin 7) := contacts Q (Q.vertex i)
  have room0 : 0+3≤6 := by decide
  have room3 : 3+3≤6 := by decide
  have disjoint (h : Nat) (room : h+3≤6) (i j : Fin 4)
      (step : i.val+1=j.val) (z : Z) : ¬(row h room i z ∧ row h room j z) :=
    consecutive_disjoint G P Q apart detour h room i j step z
  by_contra! noFan
  have paid (h : Nat) (room : h+3≤6) : score h room≤Fintype.card Z+2 :=
    FourRowNoDoubleFan.score_le G P Q apart detour h room (fun witness=>(noFan h room).false (Classical.choice witness))
  have left := paid 0 room0
  have right := paid 3 room3
  have split (h : Nat) (room : h+3≤6) :
      4*δ≤fourSum (fun i=>contacts P (A h room i).val)+
        fourSum (fun i=>contacts Q (A h room i).val)+score h room := by
    have total := four_split G minimum P Q apart (A h room)
    unfold fourSum at total ⊢
    dsimp only at total ⊢
    rw [exterior_rows G P Q apart (A h room) 0,exterior_rows G P Q apart (A h room) 1,
      exterior_rows G P Q apart (A h room) 2,exterior_rows G P Q apart (A h room) 3] at total
    exact total
  have l := split 0 room0
  have r := split 3 room3
  change 4*δ≤u 0+u 1+u 2+u 3+(v 0+v 1+v 2+v 3)+score 0 room0 at l
  change 4*δ≤u 3+u 4+u 5+u 6+(v 3+v 4+v 5+v 6)+score 3 room3 at r
  have vBound (i : Fin 7) : v i≤6 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have e6 := vBound 6
  have order := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at order
  have middle : 2*u 3≤p+2 := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 3)
    (fun i=>apart i 3)
  have all := CroppedUnorderedGapBudget.selected_injective G P Q apart standard
    (id : Fin 7→Fin 7) (fun _ _ eq=>eq)
  change (∑ j : Fin 7,u j)+(p+7)/8≤p+7 at all
  rw [sum_seven] at all
  have weighted : 25≤(∑ i : Fin 7,v i)+v 3 := by
    rw [sum_seven]
    omega
  have repeatWindow (h : Nat) (room : h+3≤6)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 4) (ij : i<j) (z w : Z)
      (iz : row h room i z) (jz : row h room j z)
      (iw : row h room i w) (jw : row h room j w) : z=w := by
    by_cases near : i.val+1=j.val
    · exact (disjoint h room i j near z ⟨iz,jz⟩).elim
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
    apply none
    refine ⟨⟨i,j,by omega,sample,once,?_,?_⟩⟩
    · intro x
      rcases finite x with rfl|rfl
      · exact iz
      exact iw
    intro x
    rcases finite x with rfl|rfl
    · exact jz
    exact jw
  have localized (h : Nat) (room : h+3≤6)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 7) (sorted : i<j) (low : h ≤ i.val) (high : j.val≤h+3)
      (z w : Z) (iz : G.Adj (Q.vertex i) z.val.val) (jz : G.Adj (Q.vertex j) z.val.val)
      (iw : G.Adj (Q.vertex i) w.val.val) (jw : G.Adj (Q.vertex j) w.val.val) : z=w := by
    have orderIJ : i.val < j.val := sorted
    let a : Fin 4 := ⟨i.val-h,by omega⟩
    let b : Fin 4 := ⟨j.val-h,by omega⟩
    have ai : (⟨h+a.val,by have t:=a.isLt; omega⟩ : Fin 7)=i := Fin.ext (by dsimp [a];omega)
    have bj : (⟨h+b.val,by have t:=b.isLt; omega⟩ : Fin 7)=j := Fin.ext (by dsimp [b];omega)
    have first (x : Z) (e : G.Adj (Q.vertex i) x.val.val) : row h room a x := by
      change G.Adj (Q.vertex ⟨h+a.val,_⟩) x.val.val
      rwa [ai]
    have last (x : Z) (e : G.Adj (Q.vertex j) x.val.val) : row h room b x := by
      change G.Adj (Q.vertex ⟨h+b.val,_⟩) x.val.val
      rwa [bj]
    exact repeatWindow h room none a b (by change i.val-h < j.val-h; omega) z w
      (first z iz) (last z jz) (first w iw) (last w jw)
  let M := Odd36SixDetourMissing.missing G Q
  have exactSize := Odd36SixDetourMissing.card_exact G Q
  change 2*M.card+(∑ i : Fin 7,v i)=42 at exactSize
  have deficit := Odd36SixDetourMissing.deficit G Q 3
  change v 3+Odd36SixDetourPlans.holes M 3≤6 at deficit
  have small : M.card≤11 := by omega
  have screened : Odd29SixDetourStock9.Screen M := by
    constructor
    · omega
    intro h
    let room : h.val+3≤6 := by have hi:=h.isLt;omega
    let index := Odd29SixDetourStock9.windowSlot h
    have scoreBound := paid h.val room
    let E := T.window (D:=3) ⟨h.val,by omega⟩
    have contactsBound : fourSum (fun i=>contacts P (A h.val room i).val)+3≤p+4 := by
      have cropped := CroppedUnorderedGapBudget.selected_injective G P (forgetOutside P E)
        (fun i j=>(E.vertex j).property i) standard (id : Fin 4→Fin 4) (fun _ _ eq=>eq)
      change (∑ i : Fin 4,contacts P (A h.val room i).val)+(p+4)/5≤p+4 at cropped
      rw [Odd36SixDetourScore.sum_four] at cropped
      exact le_trans (Nat.add_le_add_left (by omega : 3≤(p+4)/5) _) cropped
    have counted := split h.val room
    let deg (i : Fin 4) := contacts Q (Q.vertex (index i))
    have sumBound : 4*δ+3≤p+4+(∑ i : Fin 4,deg i)+score h.val room := by
      have four : fourSum deg=(∑ i : Fin 4,deg i) := (Odd36SixDetourScore.sum_four deg).symm
      change 4*δ≤fourSum (fun i=>contacts P (A h.val room i).val)+fourSum deg+score h.val room at counted
      rw [four] at counted
      omega
    have all := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4)))
      (fun i _=>Odd36SixDetourMissing.deficit G Q (index i))
    change (∑ i : Fin 4,(deg i+Odd36SixDetourPlans.holes M (index i)))≤∑ _ : Fin 4,6 at all
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul,Nat.reduceMul] at all
    change (∑ i : Fin 4,Odd36SixDetourPlans.holes M (index i))≤14
    omega
  exact C38SixDetourStock.impossible G minimum margin six floor stock long roof P Q apart standard detour small screened
    (fun h good i j ordered low high z w zi zj wi wj=>by
      have hBound : h.val≤3 := good
      have room : h.val+3≤6 := by omega
      exact localized h.val room (fun many=>(noFan h.val room).false (Classical.choice many))
        i j ordered low high z w zi zj wi wj)

#print axioms recruit
end Erdos556External.C38SixDetourRecruit

/- C38SixFanMechanics -/

namespace Erdos556External.C38SixFanMechanics
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Even20SixFan6
set_option autoImplicit false
universe u

open Even20SixFanMechanics6 (LocalSelection)

private theorem exclude_front {V : Type u} [Fintype V] {p δ h surplus : Nat} (selection : LocalSelection) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (stock : 39≤δ+surplus) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (room : h+3≤6) (front : h=0 ∨ h=1)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Core 6)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (heavy : 11<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) : False := by
  classical
  have ne : i≠j := fun eq=>by have near:=gap.2.1;rw [eq] at near;omega
  obtain ⟨a,canA,countA,linksA,fullB⟩ := Odd34FanWitness.six G P Q apart detour b i j ne bi bj
  obtain ⟨d,canD,countD,linksD,fullC⟩ := Odd34FanWitness.six G P Q apart detour c i j ne ci cj
  let M := missing G Q h
  have ceiling := coreBudget G Q h room
  change M.card+_+_≤2*6 at ceiling
  have admissible : ∀ e∈M,e∈available h := by
    intro e mem
    exact in_available h e ((Finset.mem_filter.mp mem).2.1)
  have count_le (tag : Option (Option (Core 6))) : count tag≤4 := by
    cases tag with
    | none => decide
    | some extra => cases extra <;> decide +revert
  have maxB := count_le a
  have maxC := count_le d
  have slots : ((available (q:=6) h).toFinset).card=8 := by
    rcases front with rfl|rfl <;> decide +kernel
  have cardM := Finset.card_le_card (show M⊆(available (q:=6) h).toFinset from
    fun e mem=>List.mem_toFinset.mpr (admissible e mem))
  have few : M.card≤8 := by omega
  obtain ⟨pair,first,last⟩ := Odd35LowWitness.classify_ends room i j gap
  change (ends h pair).1=i at first
  change (ends h pair).2=j at last
  let S : Shape 6 := ⟨h,M,(ends h pair).1,(ends h pair).2,a,d⟩
  have guard : localBound S := by
    change (h=0 ∨ h=1) ∧ 11+M.card < 12+count a+count d ∧
      noCollision (ends h pair).1 (ends h pair).2 a=true ∧
      noCollision (ends h pair).1 (ends h pair).2 d=true ∧ Odd33SixFanCertificate.oddGuard S
    rw [first,last]
    refine ⟨by omega,?_,canA,canD,?_⟩
    · omega
    intro full e listed hinge
    have misses := full.elim (fun full=>Odd34FanWitness.noOddChords G P Q apart detour b (fullB full))
      (fun full=>Odd34FanWitness.noOddChords G P Q apart detour c (fullC full))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hinge,?_⟩
    rcases listed with rfl|rfl|rfl
    · exact misses.1
    · exact misses.2.1
    exact misses.2.2
  have result := selection h M pair a d front admissible few guard
  have bPhysical (k : Core 6) : back S.b S.i S.j k=true ↔ G.Adj (Q.vertex k) b.val.val := by
    change back a (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksA k
  have cPhysical (k : Core 6) : back S.c S.i S.j k=true ↔ G.Adj (Q.vertex k) c.val.val := by
    change back d (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksD k
  let bounds := Odd29FanData.Bounds.fromShape S
  have known := known_real b c S rfl bPhysical cPhysical
  have upper := upper_real b c S rfl bPhysical cPhysical
  rcases result with direct|⟨W,cover,tight⟩|⟨W,x,y,paired,sharp⟩|⟨plan,checked⟩
  · exact C38FanBounds.exclude G minimum margin six stock long (by decide) P Q apart standard detour
      b c different bounds known upper (Or.inl direct)
  · exact C38FanBounds.exclude G minimum margin six stock long (by decide) P Q apart standard detour
      b c different bounds known upper (Or.inr ⟨W,cover,tight⟩)
  · exact Even20FanPaired.exclude G minimum (by omega) P Q apart standard detour b c different
      bounds known upper W x y paired (sharp.trans (by decide)) (Or.inr sharp)
  exact C38FanTree.exclude G minimum margin six stock long (by decide) P Q apart standard detour
    b c different bounds known upper plan checked

theorem exclude {V : Type u} [Fintype V] {p δ h surplus : Nat} (selection : LocalSelection) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (stock : 39≤δ+surplus) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (room : h+3≤6)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Fin 7)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (heavy : 11<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) : False := by
  by_cases front : h=0 ∨ h=1
  · exact exclude_front selection G minimum margin six stock long P Q apart standard detour room front b c
      different i j gap bi bj ci cj heavy
  let m := 3-h
  have mirroredRoom : m+3≤6 := by dsimp [m]; omega
  have mirroredFront : m=0 ∨ m=1 := by dsimp [m]; omega
  let symm : ∀ x y,G.Adj x y→G.Adj y x := fun _ _ hh=>hh.symm
  let reverse (k : Fin 7) : Fin 7 := ⟨6-k.val,by omega⟩
  let R : Path G.Adj 7 := PathExtension.reversed symm Q
  have apartR (u : Fin (p+1)) (k : Fin 7) : P.vertex u≠R.vertex k := apart u (reverse k)
  let bR : Exterior P R apartR := ⟨b.val,fun k=>b.property (reverse k)⟩
  let cR : Exterior P R apartR := ⟨c.val,fun k=>c.property (reverse k)⟩
  have distinct : bR≠cR := by
    intro eq
    apply different
    apply Subtype.ext
    have same := congrArg Subtype.val eq
    exact same
  have sameOne : R.vertex (⟨m+1,by omega⟩ : Fin 7)=Q.vertex ⟨h+2,by omega⟩ := by
    change Q.vertex ⟨6-(m+1),_⟩=Q.vertex ⟨h+2,_⟩
    congr 1
    apply Fin.ext
    dsimp [m]
    omega
  have sameTwo : R.vertex (⟨m+2,by omega⟩ : Fin 7)=Q.vertex ⟨h+1,by omega⟩ := by
    change Q.vertex ⟨6-(m+2),_⟩=Q.vertex ⟨h+1,_⟩
    congr 1
    apply Fin.ext
    dsimp [m]
    omega
  have pay : 11<contacts R bR.val.val+contacts R cR.val.val+
      contacts R (R.vertex ⟨m+1,by omega⟩)+contacts R (R.vertex ⟨m+2,by omega⟩) := by
    rw [sameOne,sameTwo]
    dsimp only [R,bR,cR]
    simp only [PathExtension.contacts_reversed]
    omega
  have restored (k : Fin 7) : R.vertex (reverse k)=Q.vertex k := by
    change Q.vertex (reverse (reverse k))=Q.vertex k
    congr 1
    apply Fin.ext
    change 6-(6-k.val)=k.val
    omega
  have rGap : m ≤ (reverse j).val ∧ (reverse j).val+1 < (reverse i).val ∧ (reverse i).val≤m+3 := by
    obtain ⟨low,far,high⟩ := gap
    dsimp [reverse,m]
    omega
  have none : ¬OutsideExtension P R := by
    rintro ⟨d,lo,hi,W,start,finish,away⟩
    apply detour
    refine ⟨d,lo,hi,PathExtension.reversed symm W,?_,?_,?_⟩
    · have index : (⟨6+d-0,by omega⟩ : Fin (6+d+1))=⟨6+d,by omega⟩ :=
        Fin.ext (Nat.sub_zero _)
      change W.vertex ⟨6+d-0,by omega⟩=Q.vertex 0
      rw [index]
      exact finish.trans (show R.vertex ⟨6,by decide⟩=Q.vertex 0 from rfl)
    · have index : (⟨6+d-(6+d),by omega⟩ : Fin (6+d+1))=⟨0,by omega⟩ :=
        Fin.ext (Nat.sub_self _)
      change W.vertex ⟨6+d-(6+d),by omega⟩=Q.vertex 6
      rw [index]
      exact start.trans (show R.vertex ⟨0,by decide⟩=Q.vertex 6 from rfl)
    intro u k
    exact away u ⟨6+d-k.val,by omega⟩
  exact exclude_front selection G minimum margin six stock long P R apartR standard none (h:=m)
    mirroredRoom mirroredFront bR cR distinct (reverse j) (reverse i) rGap
    ((restored j).symm ▸ bj) ((restored i).symm ▸ bi)
    ((restored j).symm ▸ cj) ((restored i).symm ▸ ci) pay

#print axioms exclude
end Erdos556External.C38SixFanMechanics

/- C38SixDetourMechanics -/

namespace Erdos556External.C38SixDetourMechanics

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd34SixIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem extend {V : Type u} [Fintype V] {p δ surplus : Nat} (selection : Even20SixFanMechanics6.LocalSelection) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (floor : 27≤δ) (stock : 39≤δ+surplus) (long : 14≤p) (roof : p≤35)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 6
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,⟨fan⟩⟩ := C38SixDetourRecruit.recruit G minimum margin six long floor stock roof P Q apart noStandard noDetour
    let A := firstRows T h room
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+2 := by
      have cropped := CroppedUnorderedGapBudget.selected_injective G P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard w injective
      change (∑ r : Fin 4,contacts P (S.vertex (w r)).val)+(p+s+1)/5≤p+s+1 at cropped
      simp only [physical] at cropped
      rw [Odd36SixDetourScore.sum_four] at cropped
      change fourSum (fun r=>contacts P (B r).val)+(p+s+1)/5≤p+s+1 at cropped
      have saves : p+s+1≤p+2+(p+s+1)/5 := by omega
      omega
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    let first : Fin (q+1) := ⟨h+fan.first.val,by have := fan.first.isLt;omega⟩
    let last : Fin (q+1) := ⟨h+fan.last.val,by have := fan.last.isLt;omega⟩
    have gap : h ≤ first.val ∧ first.val+1 < last.val ∧ last.val ≤ h+3 := by
      have ends := fan.last.isLt
      have gap := fan.gap
      dsimp only [first,last]
      omega
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤11 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤11
      by_contra! heavy
      exact C38SixFanMechanics.exclude selection G minimum margin six stock long P Q apart noStandard noDetour room b c
        (fun same=>distinct (congrArg Subtype.val same)) first last gap
        (fan.starts 0) (fan.ends 0) (fan.starts 1) (fan.ends 1) heavy
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.C38SixDetourMechanics

/- C38SixDetour -/

namespace Erdos556External.C38SixDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus)
    (floor : 27≤δ) (stock : 39≤δ+surplus) (long : 14≤p) (roof : p≤35)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  C38SixDetourMechanics.extend Even20SixFanCertificate6.choose G minimum margin six floor stock long roof P Q apart

#print axioms extend
end Erdos556External.C38SixDetour
