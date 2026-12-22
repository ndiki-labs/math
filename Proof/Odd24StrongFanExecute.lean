module
import all CroppedUnorderedGapBudget
import all Odd31FanData
import all Odd34FanPhysical

namespace Erdos556External.Odd24StrongFanExecute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ) (stock : 31≤δ) (long : 14≤p)
    (width : 2≤q ∧ q≤6) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (S : Shape q) (off : S.off=missing G Q S.h)
    (bLinks : ∀ a,back S.b S.i S.j a=true ↔ G.Adj (Q.vertex a) b.val.val)
    (cLinks : ∀ a,back S.c S.i S.j a=true ↔ G.Adj (Q.vertex a) c.val.val)
    (result : (∃ order,cert S order) ∨ (∃ W : Cover q,Odd31FanData.Valid S W)) : False := by
  classical
  let label := labels b c
  have knownEdges := known_real b c S off bLinks cLinks
  have upperEdges := upper_real b c S off bLinks cLinks
  have once := labels_inj b c different
  have avoided := away b c
  have first := label_first b c
  have last := label_last b c
  rcases result with ⟨route,certified⟩|⟨W,shape⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 (Fin.ofNat _ q)
      first last route (fun i j=>known S i j=true) certified knownEdges)
  obtain ⟨rowNodup,subset,walk,shares,absent,numerical⟩ := shape
  have blocked (i j : Label q) (hit : G.Adj (label i) (label j)) :
      W.countAt S i j=true := by
    unfold Cover.countAt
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
      (W.openAt (W.atRow i) (W.atRow j)) (addPair S (W.atRow i) (W.atRow j)) route ?_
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
    (fun i j=>known S i j=true) walk knownEdges n size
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
  · have each (i : Fin k) : contacts Q (row i).val≤q := by
      by_cases inCore : ∃ j, Q.vertex j=(row i).val
      · obtain ⟨j,h⟩ := inCore
        rw [←h]
        exact contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
      let z : Exterior P Q apart := ⟨row i,fun j h=>inCore ⟨j,congrArg Subtype.val h⟩⟩
      have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour) z.val z.property
      change 2*contacts Q (row i).val≤q+2 at sparse
      have lower := width.1
      omega
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>each i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
    have eB := Fintype.card_le_of_injective (f:=(Subtype.val : {i : Fin k // G.Adj (row i).val b.val.val}→Fin k))
      Subtype.val_injective
    have eC := Fintype.card_le_of_injective (f:=(Subtype.val : {i : Fin k // G.Adj (row i).val c.val.val}→Fin k))
      Subtype.val_injective
    rw [Fintype.card_fin] at eB eC
    have len : k=5 := length
    have enoughCarrier : 5≤n+1 := by
      have bounded := Fintype.card_le_of_injective embedding injective
      rw [Fintype.card_fin,Fintype.card_fin] at bounded
      omega
    have saving : 3≤(p+n+1)/(k+1) := by rw [len];omega
    have full := congrArg (fun a : Nat=>a*δ) len
    have sumWidth := congrArg (fun a : Nat=>a*q) len
    have upper := width.2
    omega
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Core q // W.countAt S (W.atRow i) (Fin.castAdd 2 j)=true} := by
    let embed (j : {j : Core q // G.Adj (row i).val (Q.vertex j)}) :
        {j : Core q // W.countAt S (W.atRow i) (Fin.castAdd 2 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,label,labels,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤W.capQ S at sumQ
  have countExt (j : Fin 2) :
      Fintype.card {i : Fin k // G.Adj (row i).val (extras b c j).val.val}≤W.capExt S j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (extras b c j).val.val}) :
        {i : Fin k // W.countAt S (W.atRow i) (extTag q j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,label,labels,extTag,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have useB := countExt 0
  have useC := countExt 1
  change Fintype.card {i : Fin k // G.Adj (row i).val b.val.val}≤_ at useB
  change Fintype.card {i : Fin k // G.Adj (row i).val c.val.val}≤_ at useC
  have full := congrArg (fun a : Nat=>a*δ) (show k=4 from length)
  have saving : 3≤(p+n+1)/(k+1) := by rw [show k=4 from length];omega
  omega

#print axioms exclude
end Erdos556External.Odd24StrongFanExecute
