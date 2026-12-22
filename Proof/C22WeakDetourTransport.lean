module
import all C22WeakDetourData
import all C30CarrierCharge

namespace Erdos556External.C22WeakDetourTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute C22WeakDetourData
open C32WeakDetourData (Core Label Plan headLabel tailLabel)
open Odd35LowData (sameEdge)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem successor {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (a b : Core q) (h : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
  let k : Fin q := ⟨a.val,by have := b.isLt;omega⟩
  have left : k.castSucc=a := Fin.ext rfl
  have right : k.succ=b := Fin.ext h
  have hit : G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) := Q.step k
  rwa [left,right] at hit

private theorem one_short {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (i j : Fin (q+1)) (ne : i≠j) (missing : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)+1≤q := by
  classical
  let s := ((Finset.univ : Finset (Fin (q+1))).erase i).erase j
  let map : {a : Fin (q+1) // G.Adj (Q.vertex i) (Q.vertex a)} → {a // a∈s} :=
    fun a=>⟨a.val,Finset.mem_erase.mpr ⟨fun same=>missing (same ▸ a.property),Finset.mem_erase.mpr
      ⟨fun same=>G.irrefl (same ▸ a.property),Finset.mem_univ _⟩⟩⟩
  have bound := Fintype.card_le_of_injective map (fun a b e=>Subtype.ext (congrArg (fun x : {a // a∈s}=>x.val) e))
  change contacts Q (Q.vertex i)≤Fintype.card {a // a∈s} at bound
  rw [Fintype.card_coe] at bound
  have inset : j∈(Finset.univ : Finset (Fin (q+1))).erase i :=
    Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  unfold s at bound
  rw [Finset.card_erase_of_mem inset,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at bound
  have := i.isLt
  have : 0<q := by
    by_contra! small
    have z : q=0 := by omega
    subst q
    exact ne (Fin.ext (by have:=i.isLt;have:=j.isLt;omega))
  omega

theorem anchor_or_star {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 16≤δ) (roof : p≤19) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Core q)
    (avoidB : ¬G.Adj (Q.vertex i) b.val.val) (avoidC : ¬G.Adj (Q.vertex i) c.val.val) :
    (∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val) ∨
    (q=6 ∧ ∀ j : Core q,i≠j → G.Adj (Q.vertex i) (Q.vertex j)) := by
  classical
  let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  have main := BicycleLengthBound.contacts_sparse G P standard x.val x.property
  have qCap : contacts Q x.val≤q := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_cases existsZ : ∃ z : Z,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val
  · exact Or.inl existsZ
  right
  push Not at existsZ
  have empty : N=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    by_cases sameB : z=b
    · exact avoidB (by simpa [sameB,x] using hit)
    by_cases sameC : z=c
    · exact avoidC (by simpa [sameC,x] using hit)
    exact existsZ z sameB sameC (by simpa only [x] using hit)
  rw [empty,Finset.card_empty] at lower
  refine ⟨by omega,?_⟩
  intro j different
  by_contra absent
  have charge := one_short G Q i j different absent
  change contacts Q x.val+1≤q at charge
  omega

private def tagsOf {Z : Type u} (b c z : Z) (i : Fin 3) : Z :=
  if i=0 then b else if i=1 then c else z

private theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

private theorem tagsInj {Z : Type u} (b c z : Z) (bc : b≠c) (zb : z≠b) (zc : z≠c) :
    Function.Injective (tagsOf b c z) := by
  intro i j same
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> simp_all [tagsOf]

theorem excludeUsing {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 16≤δ) (credit : 20≤δ+surplus) (heavy : 38≤2*δ+surplus) (long : 16≤p) (roof : p≤19)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c z : Exterior P Q apart) (different : b≠c) (zb : z≠b) (zc : z≠c)
    (S : State q)
    (toB : ∀ i, i∈S.first ↔ G.Adj (Q.vertex i) b.val.val)
    (toC : ∀ i, i∈S.second ↔ G.Adj (Q.vertex i) c.val.val)
    (anchor : ∀ i, some i=S.anchor → G.Adj (Q.vertex i) z.val.val)
    (star : ∀ i j,i≠j → some i=S.star → G.Adj (Q.vertex i) (Q.vertex j))
    (result : PaidOrDirect S) : False := by
  classical
  let tags := tagsOf b c z
  have onceTags := tagsInj b c z different zb zc
  let label : Label q→V := Fin.append Q.vertex (fun k : Fin 3=>(tags k).val.val)
  have coreLabel (i : Core q) : label (Fin.castAdd 3 i)=Q.vertex i := by simp [label]
  have tagLabel (i : Fin 3) : label (Fin.natAdd (q+1) i)=(tags i).val.val := by simp [label]
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ i
    · intro x j
      refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
      · intro y eq
        rw [coreLabel,coreLabel] at eq
        exact congrArg (Fin.castAdd 3) (Q.injective eq)
      intro y eq
      rw [coreLabel,tagLabel] at eq
      exact ((tags y).property x (Subtype.ext eq)).elim
    intro x j
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
    · intro y eq
      rw [tagLabel,coreLabel] at eq
      exact ((tags x).property y (Subtype.ext eq.symm)).elim
    intro y eq
    rw [tagLabel,tagLabel] at eq
    exact congrArg (Fin.natAdd (q+1)) (onceTags (Subtype.ext (Subtype.ext eq)))
  have avoided (i : Fin (p+1)) (j : Label q) : P.vertex i≠label j := by
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
    · intro d
      rw [coreLabel]
      exact apart i d
    intro d
    rw [tagLabel]
    exact (tags d).val.property i
  have first : label (headLabel q)=Q.vertex 0 := coreLabel 0
  have last : label (tailLabel q)=Q.vertex ⟨q,by omega⟩ := coreLabel (Fin.last q)
  have knownCross (x : Core q) (y : Fin 3) (hit : cross S x y=true) :
      G.Adj (Q.vertex x) (tags y).val.val := by
    rcases cases3 y with rfl|rfl|rfl
    · simp [cross] at hit
      simpa [tags,tagsOf] using (toB x).mp hit
    · simp [cross] at hit
      simpa [tags,tagsOf] using (toC x).mp hit
    simp [cross] at hit
    simpa [tags,tagsOf] using anchor x hit
  have upperCross (x : Core q) (y : Fin 3) (hit : G.Adj (Q.vertex x) (tags y).val.val) :
      (decide (y=2) || cross S x y)=true := by
    rcases cases3 y with rfl|rfl|rfl
    · have inside := (toB x).mpr (by simpa [tags,tagsOf] using hit)
      simp [cross,inside]
    · have inside := (toC x).mpr (by simpa [tags,tagsOf] using hit)
      simp [cross,inside]
    simp
  have knownSound (i j : Label q) (h : known S i j=true) : G.Adj (label i) (label j) := by
    revert h
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ i
    · intro x
      refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
      · intro y hit
        rw [coreLabel,coreLabel]
        simp only [known,Fin.addCases_left,decide_eq_true_eq] at hit
        rcases hit with next|prev|⟨ne,fromStar|toStar⟩
        · exact successor G Q x y next
        · exact (successor G Q y x prev).symm
        · exact star x y ne fromStar
        exact (star y x ne.symm toStar).symm
      intro y hit
      rw [coreLabel,tagLabel]
      exact knownCross x y (by simpa only [known,Fin.addCases_left,Fin.addCases_right] using hit)
    intro x
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
    · intro y hit
      rw [tagLabel,coreLabel]
      exact (knownCross y x (by simpa only [known,Fin.addCases_left,Fin.addCases_right] using hit)).symm
    intro y hit
    simp [known] at hit
  have upperSound (i j : Label q) (h : G.Adj (label i) (label j)) : possible S i j=true := by
    revert h
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ i
    · intro x
      refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
      · intro y hit
        rw [coreLabel,coreLabel] at hit
        have h : x≠y := fun eq=>G.irrefl (eq ▸ hit)
        simp [possible,h]
      intro y hit
      rw [coreLabel,tagLabel] at hit
      simpa only [possible,Fin.addCases_left,Fin.addCases_right] using upperCross x y hit
    intro x
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
    · intro y hit
      rw [tagLabel,coreLabel] at hit
      simpa only [possible,Fin.addCases_left,Fin.addCases_right] using upperCross y x hit.symm
    intro y hit
    rw [tagLabel,tagLabel] at hit
    have h : y≠x := fun eq=>G.irrefl (eq ▸ hit)
    simp [possible,h]
  rcases result with ⟨route,certified⟩|⟨W,verified⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided (headLabel q) (tailLabel q)
      first last route (fun i j=>known S i j=true) certified knownSound)
  obtain ⟨carrierCount,rowCount,_,rowIdentity,walk,subset,shares,absent,numerical⟩ := verified
  let r := W.carried.length
  let k := r+W.detached.length
  let row (i : Fin k) : Outside P := ⟨label (W.row i),fun j=>avoided j _⟩
  have blocked (i j : Label q) (hit : G.Adj (label i) (label j)) : counted S W i j=true := by
    unfold counted
    rw [upperSound i j hit, Bool.true_and]
    cases h : W.exclusions.any (fun a=>sameEdge i j a.1.1 a.1.2) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a,mem,pair⟩ := List.any_eq_true.mp h
      have extra := of_decide_eq_true pair
      have valid := of_decide_eq_true (List.all_eq_true.mp absent a mem)
      apply detour
      apply Odd35LocalRoute.extend G P Q label once avoided (headLabel q) (tailLabel q)
        first last a.2 _ valid
      intro x y edge
      rcases edge with edge|edge
      · exact knownSound x y edge
      rcases of_decide_eq_true edge with ⟨ab,cd⟩|⟨ab,cd⟩ <;>
        rcases extra with ⟨iEq,jEq⟩|⟨iEq,jEq⟩
      · simpa [ab,cd,iEq,jEq] using hit
      · simpa [ab,cd,iEq,jEq] using hit.symm
      · simpa [ab,cd,iEq,jEq] using hit.symm
      · simpa [ab,cd,iEq,jEq] using hit
  have shared (i j : Fin k) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Label q)) : V := x.elim w.val.val label
    have avoidsZ (x : Label q) : label x≠w.val.val := by
      refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ x
      · intro a
        rw [coreLabel]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      rw [tagLabel]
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
    have safe (a : Fin (p+1)) (x : Option (Label q)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact w.val.property a
      | some x => exact avoided a x
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some (headLabel q)) (some (tailLabel q)) first last
      (W.openAt (W.row i) (W.row j)) (gain S (W.row i) (W.row j)) (shares i j differentRows) ?_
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
      | some y => exact knownSound x y edge
  let n := W.carrier.length-1
  have inside (i : Fin r) : W.on i∈W.carrier := List.contains_iff_mem.mp (subset i)
  have size : W.carrier.length=n+1 := by
    obtain ⟨j,_⟩ := List.mem_iff_get.mp (inside ⟨0,by dsimp [r];omega⟩)
    have positive := Nat.zero_lt_of_lt j.isLt
    dsimp [n]
    omega
  obtain ⟨T,carrierTags⟩ := carrier G label once (headLabel q) W.carrier
    (fun i j=>known S i j=true) walk knownSound n size
  have atCarrier (i : Fin r) : ∃ j : Fin (n+1),T.vertex j=(row (i.castAdd W.detached.length)).val := by
    obtain ⟨j,tag⟩ := List.mem_iff_get.mp (inside i)
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [carrierTags]
    change label (atIndex (headLabel q) W.carrier j.val)=label (W.row (i.castAdd W.detached.length))
    apply congrArg label
    simp only [Plan.row,Fin.addCases_left]
    simpa only [atIndex,getElem?_pos W.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using tag
  choose placement positions using atCarrier
  have injective : Function.Injective placement := by
    intro i j eq
    apply Fin.ext
    exact congrArg (fun x : Fin k=>x.val) (rowIdentity (once
      ((positions i).symm.trans ((congrArg T.vertex eq).trans (positions j)))))
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have countQ (i : Fin k) : contacts Q (row i).val ≤
      Fintype.card {j : Core q // counted S W (W.row i) (Fin.castAdd 3 j)=true} := by
    let embed (j : {j : Core q // G.Adj (row i).val (Q.vertex j)}) :
        {j : Core q // counted S W (W.row i) (Fin.castAdd 3 j)=true} :=
      ⟨j.val,blocked _ _ (by simpa only [row,coreLabel] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>countQ i)
  change _≤coreCharge S W at sumQ
  have countExt (j : Fin 3) :
      Fintype.card {i : Fin k // G.Adj (row i).val (tags j).val.val}≤tagCharge S W j := by
    let embed (i : {i : Fin k // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin k // counted S W (W.row i) (Fin.natAdd (q+1) j)=true} :=
      ⟨i.val,blocked _ _ (by simpa only [row,tagLabel] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun j _=>countExt j)
  have exactGuard := numerical (⟨p,by omega⟩ : Fin 20) long
  change C22WeakDetourData.rangeGuard p (coreCharge S W+∑ j,tagCharge S W j) W at exactGuard
  unfold C22WeakDetourData.rangeGuard at exactGuard
  dsimp only [n] at size
  change W.carrier.length=n+1 at size
  rw [size,←Nat.add_assoc p n 1] at exactGuard
  have payment := C22WeakDetourData.charge_le (W.carried.length+W.detached.length) stock credit heavy
  exact C30CarrierCharge.impossible G minimum margin rowCount P Q apart standard row tags onceTags
    shared T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) (by omega)

#print axioms anchor_or_star
#print axioms excludeUsing
end Erdos556External.C22WeakDetourTransport
