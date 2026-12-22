module
import all Even20FanBounds
import all CroppedUnorderedGapBudget
import all Odd29FanData
import all Odd34FanPhysical
import all Even20FanTree

/- C38FanBounds -/

namespace Erdos556External.C38FanBounds
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd29FanData
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (stock : 39≤δ+surplus) (long : 14≤p)
    (width : q≤6) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (S : Bounds q)
    (knownEdges : ∀ i j,S.known i j=true → G.Adj (labels b c i) (labels b c j))
    (upperEdges : ∀ i j,G.Adj (labels b c i) (labels b c j) → S.upper i j=true)
    (result : (∃ order,certBounds S order) ∨ ∃ W : Cover q,Even20FanBounds.Valid S W ∧ Even20FanBounds.Tight S W) : False := by
  classical
  let label := labels b c
  have once := labels_inj b c different
  have avoided := away b c
  have first := label_first b c
  have last := label_last b c
  rcases result with ⟨route,certified⟩|⟨W,shape,tight⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 (Fin.ofNat _ q)
      first last route (fun i j=>S.known i j=true) certified knownEdges)
  obtain ⟨rowNodup,subset,walk,shares,absent,numerical⟩ := shape
  have blocked (i j : Label q) (hit : G.Adj (label i) (label j)) :
      countAt S W i j=true := by
    unfold countAt
    apply Bool.and_eq_true_iff.mpr
    refine ⟨upperEdges i j hit,?_⟩
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro member
    obtain ⟨⟨⟨a,d⟩,order⟩,inList,used⟩ := List.any_eq_true.mp member
    have reach : G.Adj (label a) (label d) := by
      rcases (of_decide_eq_true used) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hit
      exact hit.symm
    have correct := of_decide_eq_true (List.all_eq_true.mp absent _ inList)
    apply detour
    refine Odd35LocalRoute.extend G P Q label once avoided 0 (Fin.ofNat _ q)
      first last order _ correct (fun x y willing=>?_ )
    rcases willing with regular|extra
    · exact knownEdges _ _ regular
    rcases (of_decide_eq_true extra) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact reach
    exact reach.symm
  let k := W.rows.length
  let row (i : Fin k) : Outside P := ⟨label (W.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective W.atRow := by
    intro a d eq
    apply Fin.ext
    exact rowNodup.eq_of_getElem_eq a.isLt d.isLt eq
  have rowMem (i : Fin k) : W.atRow i∈W.rows := List.get_mem W.rows i
  have shared (i j : Fin k) (differentRows : i≠j) (z : Exterior P Q apart) (zb : z≠b) (zc : z≠c)
      (left : G.Adj (row i).val z.val.val) (right : G.Adj (row j).val z.val.val) : False := by
    let withZ (x : Option (Label q)) : V := x.elim z.val.val label
    have avoidsZ (x : Label q) : label x≠z.val.val := by
      refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ x
      · intro a different
        apply z.property a
        apply Subtype.ext
        change Q.vertex a=z.val.val
        simpa [label,labels] using different
      intro a same
      have options : a=0 ∨ a=1 := by omega
      rcases options with rfl|rfl
      · exact zb (Subtype.ext (Subtype.ext (by simpa [label,labels,extras] using same.symm)))
      exact zc (Subtype.ext (Subtype.ext (by simpa [label,labels,extras] using same.symm)))
    have named : Function.Injective withZ := by
      intro a d equal
      cases a with
      | none =>
        cases d with
        | none => rfl
        | some d => exact (avoidsZ d equal.symm).elim
      | some a =>
        cases d with
        | none => exact (avoidsZ a equal).elim
        | some d => exact congrArg some (once equal)
    have safe (a : Fin (p+1)) (x : Option (Label q)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact z.val.property a
      | some x => exact avoided a x
    have route := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp shares _ (rowMem i)) _ (rowMem j))
      (fun hit=>differentRows (rowIdentity hit))
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some (Fin.ofNat _ q)) first last
      (W.openAt (W.atRow i) (W.atRow j)) (Odd29FanData.addPair S (W.atRow i) (W.atRow j)) route ?_
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y =>
        rcases edge with rfl|rfl
        · exact left.symm
        exact right.symm
    | some x =>
      cases y with
      | none =>
        rcases edge with rfl|rfl
        · exact left
        exact right
      | some y => exact knownEdges x y edge
  let n := W.carrier.length-1
  have inside (i : Fin k) : W.atRow i∈W.carrier :=
    List.contains_iff_mem.mp (List.all_eq_true.mp subset _ (rowMem i))
  have size : W.carrier.length=n+1 := by
    have positive : 0<W.carrier.length := by
      have big : 0<W.rows.length := by rcases numerical with ⟨h,_⟩|⟨h,_⟩ <;> omega
      have t := inside ⟨0,big⟩
      obtain ⟨i, _⟩ := List.mem_iff_get.mp t
      exact Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 W.carrier
    (fun i j=>S.known i j=true) walk knownEdges n size
  have atCarrier (i : Fin k) : ∃ j : Fin (n+1),T.vertex j=(row i).val := by
    obtain ⟨j,tag⟩ := List.mem_iff_get.mp (inside i)
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [carrierTags]
    change label (atIndex 0 W.carrier j.val)=label (W.atRow i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos W.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using tag
  choose embedding positions using atCarrier
  have injective : Function.Injective embedding := by
    intro i j eq
    apply rowIdentity
    apply once
    exact (positions i).symm.trans ((congrArg T.vertex eq).trans (positions j))
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have payP := CroppedUnorderedGapBudget.selected_injective G P T disjointT standard embedding injective
  simp only [positions] at payP
  have charge := Odd35LocalAccounting.charge G minimum P Q apart row b c different shared
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card (Exterior P Q apart) at order
  rcases numerical with ⟨length,carrierBound⟩|⟨length,enough⟩
  · let bid (i : Fin k) : Nat := if G.Adj (row i).val b.val.val then 1 else 0
    let cid (i : Fin k) : Nat := if G.Adj (row i).val c.val.val then 1 else 0
    have kind (a : Label q) :
        (∃ j,Q.vertex j=label a) ∨ label a=b.val.val ∨ label a=c.val.val := by
      refine Fin.addCases (m:=q+1) (n:=2) ?_ ?_ a
      · intro j
        exact Or.inl ⟨j,by simp [label,labels]⟩
      intro j
      have two : j=0 ∨ j=1 := by omega
      rcases two with rfl|rfl
      · exact Or.inr (Or.inl (by simp [label,labels,extras]))
      exact Or.inr (Or.inr (by simp [label,labels,extras]))
    have each (i : Fin k) : contacts Q (row i).val+bid i+cid i≤q+2 := by
      have one : bid i≤1 := by unfold bid;split <;> omega
      have two : cid i≤1 := by unfold cid;split <;> omega
      have broad : contacts Q (row i).val≤q+1 :=
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
      rcases kind (W.atRow i) with ⟨j,onQ⟩|atB|atC
      · change Q.vertex j=(row i).val at onQ
        have inner := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
        rw [onQ] at inner
        omega
      · have identity : (row i).val=b.val.val := atB
        have zero : bid i=0 := by simp [bid,identity]
        omega
      have identity : (row i).val=c.val.val := atC
      have zero : cid i=0 := by simp [cid,identity]
      omega
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>each i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Nat.nsmul_eq_mul] at sum
    have count (f : Fin k→Prop) [DecidablePred f] :
        (∑ i : Fin k,(if f i then 1 else 0 : Nat))=Fintype.card {i // f i} := by
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Fintype.card_subtype]
    have eB : (∑ i : Fin k,bid i)=Fintype.card {i : Fin k // G.Adj (row i).val b.val.val} :=
      count _
    have eC : (∑ i : Fin k,cid i)=Fintype.card {i : Fin k // G.Adj (row i).val c.val.val} :=
      count _
    rw [eB,eC] at sum
    have len : k=5 := length
    have enoughCarrier : 5≤n+1 := by
      have bounded := Fintype.card_le_of_injective embedding injective
      rw [Fintype.card_fin,Fintype.card_fin] at bounded
      omega
    have saving : 3≤(p+n+1)/(k+1) := by rw [len];omega
    have full := congrArg (fun a : Nat=>a*δ) len
    have sumWidth := congrArg (fun a : Nat=>a*q) len
    omega
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Core q // countAt S W (W.atRow i) (Fin.castAdd 2 j)=true} := by
    let embed (j : {j : Core q // G.Adj (row i).val (Q.vertex j)}) :
        {j : Core q // countAt S W (W.atRow i) (Fin.castAdd 2 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,label,labels,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤capQ S W at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin k // G.Adj (row i).val (extras b c j).val.val}≤capExt S W j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (extras b c j).val.val}) :
        {i : Fin k // countAt S W (W.atRow i) (extTag q j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,label,labels,extTag,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have useB := countExt 0
  have useC := countExt 1
  change Fintype.card {i : Fin k // G.Adj (row i).val b.val.val}≤_ at useB
  change Fintype.card {i : Fin k // G.Adj (row i).val c.val.val}≤_ at useC
  have full := congrArg (fun a : Nat=>a*δ) (show k=4 from length)
  have enoughCarrier : 4≤n+1 := by
    have guarantee := Fintype.card_le_of_injective embedding injective
    rw [Fintype.card_fin,Fintype.card_fin] at guarantee
    omega
  have saving : 3≤(p+n+1)/(k+1) := by rw [show k=4 from length];omega
  rcases tight length with carrierRoom|narrow
  · have stronger : 4≤(p+n+1)/(k+1) := by rw [show k=4 from length];omega
    omega
  omega

#print axioms exclude
end Erdos556External.C38FanBounds

/- C38FanTree -/

namespace Erdos556External.C38FanTree
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd29FanData
set_option autoImplicit false
universe u

open Even20FanTree (Plan check)

theorem exclude {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (stock : 39≤δ+surplus)
    (long : 14≤p) (width : q≤6) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c) (S : Bounds q)
    (lower : ∀ i j,S.known i j=true → G.Adj (labels b c i) (labels b c j))
    (upper : ∀ i j,G.Adj (labels b c i) (labels b c j) → S.upper i j=true)
    (plan : Plan q) (ready : check S plan=true) : False := by
  let L := labels b c
  induction plan generalizing S with
  | direct route =>
    exact C38FanBounds.exclude G minimum margin six stock long width P Q apart standard detour b c different
      S lower upper (Or.inl ⟨route,of_decide_eq_true ready⟩)
  | cover W =>
    exact C38FanBounds.exclude G minimum margin six stock long width P Q apart standard detour b c different
      S lower upper (Or.inr ⟨W,of_decide_eq_true ready⟩)
  | branch e no yes ihNo ihYes =>
    obtain ⟨readyNo,readyYes⟩ := Bool.and_eq_true_iff.mp ready
    by_cases actual : G.Adj (L e.1) (L e.2)
    · apply ihYes (S.test e true) ?_ ?_ readyYes
      · intro i j hit
        change (S.known i j || (true && sameEdge i j e.1 e.2))=true at hit
        rcases Bool.or_eq_true_iff.mp hit with usual|extra
        · exact lower _ _ usual
        rcases of_decide_eq_true (Bool.and_eq_true_iff.mp extra).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact actual
        exact actual.symm
      intro i j hit
      change (S.upper i j && (true || !sameEdge i j e.1 e.2))=true
      simp [upper i j hit]
    apply ihNo (S.test e false) ?_ ?_ readyNo
    · intro i j hit
      apply lower i j
      simpa only [Bounds.test,Bool.false_and,Bool.or_false] using hit
    intro i j hit
    change (S.upper i j && (false || !sameEdge i j e.1 e.2))=true
    simp only [Bool.false_or,Bool.and_eq_true,Bool.not_eq_true']
    refine ⟨upper i j hit,Bool.eq_false_of_not_eq_true ?_⟩
    intro extra
    apply actual
    rcases of_decide_eq_true extra with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hit
    exact hit.symm

#print axioms exclude
end Erdos556External.C38FanTree
