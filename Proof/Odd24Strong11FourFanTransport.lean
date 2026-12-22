module
import all Odd35LowPhysical
import all Odd29FourFanData9
import all Odd33TaggedAccounting
import all Odd24Strong11FourFarNeighbor
import all CroppedUnorderedGapBudget
import all Odd24Strong11FourExtraNeighbor

namespace Erdos556External.Odd24Strong11FourFanTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowPhysical Odd35LocalRoute Odd29FourFanData9
open Odd35LowData (sameEdge)
open Odd34FourFanData (Model graph)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private def extras {Z : Type u} (b c z u : Z) (i : Fin 4) : Z :=
  if i=0 then b else if i=1 then c else if i=2 then z else u

private theorem extras_inj {Z : Type u} (b c z u : Z) (bc : b≠c) (zb : z≠b) (zc : z≠c)
    (ub : u≠b) (uc : u≠c) (uz : u≠z) : Function.Injective (extras b c z u) := by
  intro i j equal
  fin_cases i <;> fin_cases j <;> simp_all [extras]
 
theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ) (stock : 31≤δ) (long : 14≤p) (roof : p≤46)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (M : Model) (physical : ∀ i j : Fin 7,graph M i j=true ↔ G.Adj (labels b c i) (labels b c j))
    (result : (∃ order,Direct M order) ∨ (∃ R,Verified R ∧ Fits M R)) : False := by
  classical
  obtain ⟨z,zb,zc,anchor⟩ := Odd24Strong11FourFarNeighbor.exists_far G minimum (by omega) (by omega) P Q apart standard b c
    1
  let excluded : Finset (Exterior P Q apart) := {b,c,z}
  have few : excluded.card≤3 := by
    simp only [excluded]
    calc
      _ ≤ ({c,z} : Finset _).card+1 := Finset.card_insert_le _ _
      _ ≤ 3 := by
        have bound := Finset.card_insert_le c ({z} : Finset (Exterior P Q apart))
        simp only [Finset.card_singleton] at bound
        omega
  obtain ⟨u,fresh,secondAnchor⟩ := Odd24Strong11FourExtraNeighbor.exists_far G minimum stock roof P Q apart
    standard detour b excluded few
  have apartTags : u≠b ∧ u≠c ∧ u≠z := by simpa [excluded] using fresh
  let tags := extras b c z u
  have tagsInj := extras_inj b c z u different zb zc apartTags.1 apartTags.2.1 apartTags.2.2
  let label : Fin 9→V := Fin.append Q.vertex (fun k : Fin 4=>(tags k).val.val)
  have coreLabel (i : Fin 5) : label (Fin.castAdd 4 i)=Q.vertex i := by
    simp [label]
  have extraLabel (i : Fin 4) : label (Fin.natAdd 5 i)=(tags i).val.val := by
    simp [label]
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
      · intro d eq
        rw [coreLabel,coreLabel] at eq
        exact congrArg (Fin.castAdd 4) (Q.injective eq)
      intro d eq
      rw [coreLabel,extraLabel] at eq
      exact ((tags d).property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
    · intro d eq
      rw [extraLabel,coreLabel] at eq
      exact ((tags a).property d (Subtype.ext eq.symm)).elim
    intro d eq
    rw [extraLabel,extraLabel] at eq
    exact congrArg (Fin.natAdd 5) (tagsInj (Subtype.ext (Subtype.ext eq)))
  have avoided (i : Fin (p+1)) (j : Fin 9) : P.vertex i≠label j := by
    refine Fin.addCases (m:=5) (n:=4) ?_ ?_ j
    · intro d
      rw [coreLabel]
      exact apart i d
    intro d
    rw [extraLabel]
    exact (tags d).val.property i
  have first : label 0=Q.vertex 0 := coreLabel 0
  have last : label 4=Q.vertex 4 := coreLabel 4
  have embed (i : Fin 7) : label (Fin.castAdd 2 i)=labels b c i := by
    refine Fin.addCases (m:=5) (n:=2) ?_ ?_ i
    · intro d
      have eq : Fin.castAdd 2 (Fin.castAdd 2 d)=Fin.castAdd 4 d := Fin.ext rfl
      rw [eq,coreLabel,labels,Fin.append_left]
    intro d
    fin_cases d <;> rfl
  have restrictBase (i : Fin 9) (h : i.val<7) : label i=labels b c ⟨i.val,h⟩ := by
    have eq : Fin.castAdd 2 (⟨i.val,h⟩ : Fin 7)=i := Fin.ext rfl
    simpa only [eq] using embed ⟨i.val,h⟩
  have baseEdge (i j : Fin 9) (h : i.val<7 ∧ j.val<7) :
      graph M ⟨i.val,h.1⟩ ⟨j.val,h.2⟩=true ↔ G.Adj (label i) (label j) := by
    rw [restrictBase i h.1,restrictBase j h.2]
    exact physical _ _
  have knownSound (i j : Fin 9) (hit : known M i j=true) : G.Adj (label i) (label j) := by
    unfold known at hit
    split at hit
    · rename_i h
      exact (baseEdge i j h).mp hit
    rcases Bool.or_eq_true_iff.mp hit with first|second
    · rcases of_decide_eq_true first with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact anchor
      exact anchor.symm
    rcases of_decide_eq_true second with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact secondAnchor
    exact secondAnchor.symm
  have upperSound (i j : Fin 9) (hit : G.Adj (label i) (label j)) : upper M i j=true := by
    unfold upper
    split
    · rename_i h
      exact (baseEdge i j h).mpr hit
    exact decide_eq_true (fun same=>G.irrefl (same ▸ hit))
  rcases result with ⟨route,certified⟩|⟨R,verified,fit⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 4
      first last route (fun i j=>known M i j=true) certified knownSound)
  let W := R.payload
  obtain ⟨rowNodup,subset,walk,shares,absent⟩ := verified
  obtain ⟨support,numerical⟩ := fit
  have knownEdges (i j : Fin 9) (hit : allowed R i j=true) :
      G.Adj (label i) (label j) := by
    obtain ⟨edge,listed,same⟩ := List.any_eq_true.mp hit
    have existsEdge := knownSound edge.1 edge.2 (List.all_eq_true.mp support edge listed)
    rcases (of_decide_eq_true same) with ⟨left,right⟩|⟨left,right⟩
    · rwa [left,right]
    rw [left,right]
    exact existsEdge.symm
  let k := W.rows.length
  let row (i : Fin k) : Outside P := ⟨label (W.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective W.atRow := by
    intro a d eq
    apply Fin.ext
    exact rowNodup.eq_of_getElem_eq a.isLt d.isLt eq
  have blocked (i j : Fin 9) (hit : G.Adj (label i) (label j)) : counted M R i j=true := by
    unfold counted
    rw [upperSound i j hit, Bool.true_and]
    cases h : R.payload.absent.any (fun r=>sameEdge i j r.1.1 r.1.2) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨r,mem,pair⟩ := List.any_eq_true.mp h
      have extra := of_decide_eq_true pair
      have valid := of_decide_eq_true (List.all_eq_true.mp absent r mem)
      apply detour
      apply Odd35LocalRoute.extend G P Q label once avoided 0 4 first last r.2 _ valid
      intro x y edge
      rcases edge with edge|edge
      · exact knownEdges x y edge
      rcases of_decide_eq_true edge with ⟨a,d⟩|⟨a,d⟩ <;>
        rcases extra with ⟨iEq,jEq⟩|⟨iEq,jEq⟩
      · simpa [a,d,iEq,jEq] using hit
      · simpa [a,d,iEq,jEq] using hit.symm
      · simpa [a,d,iEq,jEq] using hit.symm
      · simpa [a,d,iEq,jEq] using hit
  have rowMem (i : Fin k) : W.atRow i∈W.rows := List.get_mem W.rows i
  have shared (i j : Fin k) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 9)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 9) : label x≠w.val.val := by
      refine Fin.addCases (m:=5) (n:=4) ?_ ?_ x
      · intro a
        rw [coreLabel]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      rw [extraLabel]
      intro eq
      exact awayTags a (Subtype.ext (Subtype.ext eq.symm))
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
    have safe (a : Fin (p+1)) (x : Option (Fin 9)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact w.val.property a
      | some x => exact avoided a x
    have route := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp shares _ (rowMem i)) _ (rowMem j))
      (fun hit=>differentRows (rowIdentity hit))
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some (4)) first last
      (W.openAt (W.atRow i) (W.atRow j)) (gain R (W.atRow i) (W.atRow j)) route ?_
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
      have big : 0<W.rows.length := by
        change 0<R.payload.rows.length
        rcases numerical with ⟨h,_⟩|⟨h,_⟩ <;> omega
      have t := inside ⟨0,big⟩
      obtain ⟨i, _⟩ := List.mem_iff_get.mp t
      exact Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  have lengthTag : R.payload.carrier.length=n+1 := size
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 W.carrier
    (fun i j=>allowed R i j=true) walk knownEdges n size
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
  have charge := Odd33TaggedAccounting.charge G minimum P Q apart row tags tagsInj shared
  have order := split_order G P Q apart
  change Fintype.card V=p+6+Fintype.card (Exterior P Q apart) at order
  rcases numerical with ⟨length,carrierBound⟩|⟨length,enough⟩
  · have each (i : Fin k) : contacts Q (row i).val≤4 := by
      by_cases inCore : ∃ j, Q.vertex j=(row i).val
      · obtain ⟨j,h⟩ := inCore
        rw [←h]
        exact contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
      let z : Exterior P Q apart := ⟨row i,fun j h=>inCore ⟨j,congrArg Subtype.val h⟩⟩
      have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour) z.val z.property
      change 2*contacts Q (row i).val≤6 at sparse
      omega
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>each i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
    have eachExt (a : Fin 4) : Fintype.card {i : Fin k // G.Adj (row i).val (tags a).val.val}≤k :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
    have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun a _=>eachExt a)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sumExt
    have len : k=5 := length
    have full := congrArg (fun a : Nat=>a*δ) len
    have gap : 2≤(p+n+1)/(k+1) := by rw [len]; omega
    omega
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 5 // counted M R (W.atRow i) (Fin.castAdd 4 j)=true} := by
    let embed (j : {j : Fin 5 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 5 // counted M R (W.atRow i) (Fin.castAdd 4 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,coreLabel] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤costQ M R at sumQ
  have countExt (j : Fin 4) :
      Fintype.card {i : Fin k // G.Adj (row i).val (tags j).val.val}≤costExtra M R j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin k // counted M R (W.atRow i) (Fin.natAdd 5 j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,extraLabel] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun j _=>countExt j)
  have len : k=4 := length
  have full := congrArg (fun a : Nat=>a*δ) len
  have gap : 2≤(p+n+1)/(k+1) := by rw [len]; omega
  omega

#print axioms exclude
end Erdos556External.Odd24Strong11FourFanTransport
