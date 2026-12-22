module
import all C18WeakDetourData
import all C30CarrierCharge

namespace Erdos556External.C18WeakDetourTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute C18WeakDetourData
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

def tagsOf {Z : Type u} (b c z : Z) (i : Fin 3) : Z :=
  if i=0 then b else if i=1 then c else z

private theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

private theorem tagsInj {Z : Type u} (b c z : Z) (bc : b≠c) (zb : z≠b) (zc : z≠c) :
    Function.Injective (tagsOf b c z) := by
  intro i j same
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> simp_all [tagsOf]

def model {V : Type u} {p q : Nat} {G : SimpleGraph V} {P : Path G.Adj (p+1)}
    (Q : Path G.Adj (q+1)) {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (b c z : Exterior P Q apart) : Label q → V :=
  Fin.append Q.vertex (fun k : Fin 3=>(tagsOf b c z k).val.val)

def Fits {V : Type u} {q : Nat} (G : SimpleGraph V) (f : Label q → V) (S : State q) : Prop :=
  (∀ e ∈ S.yes,G.Adj (f e.1) (f e.2)) ∧ (∀ e ∈ S.no,¬ G.Adj (f e.1) (f e.2))

private theorem descend {V : Type u} {q : Nat} (G : SimpleGraph V) (f : Label q → V)
    (t : Tree q) (S : State q) (fits : Fits G f S) (ready : t.test S=true) :
    ∃ R : State q, R.first=S.first ∧ R.second=S.second ∧ R.anchor=S.anchor ∧ R.star=S.star ∧
      Fits G f R ∧ PaidOrDirect R := by
  classical
  induction t generalizing S with
  | leaf step =>
    exact ⟨S,rfl,rfl,rfl,rfl,fits,Payment.sound (step:=step) (of_decide_eq_true ready)⟩
  | fork i j l r ihl ihr =>
    have both := Bool.and_eq_true_iff.mp ready
    by_cases e : G.Adj (f i) (f j)
    · apply ihl {S with yes := (i,j)::S.yes} _ both.1
      exact ⟨fun x hx=>by rcases List.mem_cons.mp hx with rfl|h; exact e; exact fits.1 x h, fits.2⟩
    apply ihr {S with no := (i,j)::S.no} _ both.2
    exact ⟨fits.1, fun x hx=>by rcases List.mem_cons.mp hx with rfl|h; exact e; exact fits.2 x h⟩

theorem excludeUsing {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 12≤δ) (credit : 17≤δ+surplus) (heavy : 31≤2*δ+surplus) (long : 12≤p) (roof : p≤15)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c z : Exterior P Q apart) (different : b≠c) (zb : z≠b) (zc : z≠c)
    (R : State q)
    (toB : ∀ i, i∈R.first ↔ G.Adj (Q.vertex i) b.val.val)
    (toC : ∀ i, i∈R.second ↔ G.Adj (Q.vertex i) c.val.val)
    (anchor : ∀ i, some i=R.anchor → G.Adj (Q.vertex i) z.val.val)
    (star : ∀ i j,ray R i j=true → G.Adj (Q.vertex i) (Q.vertex j))
    (ok : Fits G (model Q b c z) R) (tree : Tree q) (checked : tree.test R=true) : False := by
  classical
  obtain ⟨S,s₁,s₂,s₃,s₄,fits,result⟩ := descend G _ tree R ok checked
  rw [←s₁] at toB
  rw [←s₂] at toC
  rw [←s₃] at anchor
  unfold ray at star
  rw [←s₄] at star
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
  have lowerSound (i j : Label q) (h : lower S i j=true) : G.Adj (label i) (label j) := by
    revert h
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ i
    · intro x
      refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
      · intro y hit
        rw [coreLabel,coreLabel]
        simp only [lower,Fin.addCases_left,decide_eq_true_eq] at hit
        rcases hit with next|prev|fromStar|toStar
        · exact successor G Q x y next
        · exact (successor G Q y x prev).symm
        · exact star x y fromStar
        exact (star y x toStar).symm
      intro y hit
      rw [coreLabel,tagLabel]
      exact knownCross x y (by simpa only [lower,Fin.addCases_left,Fin.addCases_right] using hit)
    intro x
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
    · intro y hit
      rw [tagLabel,coreLabel]
      exact (knownCross y x (by simpa only [lower,Fin.addCases_left,Fin.addCases_right] using hit)).symm
    intro y hit
    simp [lower] at hit
  have upperSound (i j : Label q) (h : G.Adj (label i) (label j)) : upper S i j=true := by
    revert h
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ i
    · intro x
      refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
      · intro y hit
        rw [coreLabel,coreLabel] at hit
        have h : x≠y := fun eq=>G.irrefl (eq ▸ hit)
        simp [upper,h]
      intro y hit
      rw [coreLabel,tagLabel] at hit
      simpa only [upper,Fin.addCases_left,Fin.addCases_right] using upperCross x y hit
    intro x
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
    · intro y hit
      rw [tagLabel,coreLabel] at hit
      simpa only [upper,Fin.addCases_left,Fin.addCases_right] using upperCross y x hit.symm
    intro y hit
    rw [tagLabel,tagLabel] at hit
    have h : y≠x := fun eq=>G.irrefl (eq ▸ hit)
    simp [upper,h]
  have knownSound (i j : Label q) (h : known S i j=true) : G.Adj (label i) (label j) := by
    rcases Bool.or_eq_true_iff.mp h with plain|extra
    · exact lowerSound i j plain
    obtain ⟨e,inside,eq⟩ := List.any_eq_true.mp extra
    have real : G.Adj (label e.1) (label e.2) := fits.1 e inside
    rcases of_decide_eq_true eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact real
    exact real.symm
  have possibleSound (i j : Label q) (h : G.Adj (label i) (label j)) : possible S i j=true := by
    apply Bool.and_eq_true_iff.mpr
    refine ⟨upperSound i j h,?_⟩
    cases eq : S.no.any (fun e=>sameEdge i j e.1 e.2) with
    | false => rfl
    | true =>
      obtain ⟨e,inside,pair⟩ := List.any_eq_true.mp eq
      exfalso
      apply fits.2 e inside
      rcases of_decide_eq_true pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      exact h.symm
  rcases result with ⟨route,certified⟩|⟨W,verified⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided (headLabel q) (tailLabel q)
      first last route (fun i j=>known S i j=true) certified knownSound)
  obtain ⟨carrierCount,rowCount,_,rowIdentity,walk,subset,shares,absent,numerical⟩ := verified
  let r := W.carried.length
  let k := r+W.detached.length
  let row (i : Fin k) : Outside P := ⟨label (W.row i),fun j=>avoided j _⟩
  have blocked (i j : Label q) (hit : G.Adj (label i) (label j)) : counted S W i j=true := by
    unfold counted
    rw [possibleSound i j hit, Bool.true_and]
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
  have exactGuard := numerical (⟨p,by omega⟩ : Fin 16) long
  change C18WeakDetourData.rangeGuard p (coreCharge S W+∑ j,tagCharge S W j) W at exactGuard
  unfold C18WeakDetourData.rangeGuard at exactGuard
  dsimp only [n] at size
  change W.carrier.length=n+1 at size
  rw [size,←Nat.add_assoc p n 1] at exactGuard
  have payment := C18WeakDetourData.charge_le (W.carried.length+W.detached.length) stock credit heavy
  exact C30CarrierCharge.impossible G minimum margin rowCount P Q apart standard row tags onceTags
    shared T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) (by omega)

#print axioms excludeUsing
end Erdos556External.C18WeakDetourTransport
