module
import all C32GlobalFanRecruit
import all C32CompleteFiveRoute
import all C32WeakDetourData
import all C47CarrierCharge

-- C33PrefixFanRecruit
section
namespace Erdos556External.C33PrefixFanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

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

theorem recruit {V : Type u} [Fintype V] {p q δ surplus : Nat}
    (low : 5≤q) (high : q≤6) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 23≤δ) (credit : 29≤δ+surplus) (long : 16≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin q,i.val+1<j.val ∧
      ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i.castSucc j.castSucc b c := by
  classical
  let Z := Exterior P Q apart
  let u (i : Fin q) := contacts P (Q.vertex i.castSucc)
  let v (i : Fin q) := contacts Q (Q.vertex i.castSucc)
  let line (i : Fin q) (z : Z) := G.Adj (Q.vertex i.castSucc) z.val.val
  let deg (i : Fin q) := Fintype.card {z : Z // line i z}
  let keep (ij : Fin q×Fin q) := decide (ij.1.val + 1 < ij.2.val)
  have permitted (i j : Fin q) (before : i<j) (z : Z) (first : line i z) (second : line j z) :
      keep (i,j)=true := by
    change decide (i.val + 1 < j.val)=true
    apply decide_eq_true
    by_contra! adjacent
    change i.val < j.val at before
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
        (liftOutside P Q apart) z.val z.property i.castSucc j.castSucc
        (by change i.val+1=j.val;omega) first.symm second.symm)
  by_contra missing
  have noRepeat (i j : Fin q) (before : i<j) (z w : Z)
      (iz : line i z) (jz : line j z) (iw : line i w) (jw : line j w) : z=w := by
    by_contra different
    exact missing ⟨i,j,of_decide_eq_true (permitted i j before z iz jz),z,w,different,iz,jz,iw,jw⟩
  have outer := C32SparseFanScore.score (by omega : 0<q) line keep permitted noRepeat
  change (∑ i,deg i)≤Fintype.card Z+Fintype.card {a : Fin q×Fin q // a.1<a.2 ∧ keep a=true} at outer
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  have onP : (∑ i : Fin q,u i)+(p+q)/(q+1)≤p+q := by
    let T := Q.window (D:=q-1) ⟨0,by omega⟩
    let select (i : Fin q) : Fin (q-1+1) := ⟨i.val,by have := i.isLt;omega⟩
    have once : Function.Injective select := fun i j eq=>Fin.ext (congrArg (fun x : Fin (q-1+1)=>x.val) eq)
    have pay := CroppedUnorderedGapBudget.selected_injective G P T
      (fun a b=>apart a ⟨0+b.val,by have:=b.isLt;omega⟩) standard select once
    have format (i : Fin q) : T.vertex (select i)=Q.vertex i.castSucc := by
      change Q.vertex ⟨0+i.val,_⟩=Q.vertex i.castSucc
      exact congrArg Q.vertex (Fin.ext (by simp))
    simp only [format] at pay
    have same : p+(q-1)+1=p+q := by omega
    simpa only [same] using pay
  have cap (i : Fin q) : v i≤q := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i.castSucc
  have onQ : (∑ i : Fin q,v i)≤q*q := by
    simpa using (Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin q))) (fun i _=>cap i))
  have one (i : Fin q) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex i.castSucc,fun j=>apart j i.castSucc⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin q))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have cases : q=5 ∨ q=6 := by omega
  rcases cases with rfl|rfl
  · have cardKeep : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ keep a=true}=6 := by decide +kernel
    rw [cardKeep] at outer
    by_cases complete : ∀ a b,a≠b→G.Adj (Q.vertex a) (Q.vertex b)
    · have forbid (i j : Fin 5) (before : i<j) (z : Z) (iz : line i z) (jz : line j z) :
          (fun _ : Fin 5×Fin 5=>false) (i,j)=true := by
        exact (detour (C32CompleteFiveRoute.extend G P Q apart complete i j before z iz jz)).elim
      have tight := C32SparseFanScore.score (by decide : 0<5) line (fun _=>false) forbid noRepeat
      have zero : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ false=true}=0 := by decide +kernel
      rw [zero] at tight
      change (∑ i,deg i)≤Fintype.card Z+0 at tight
      omega
    push Not at complete
    obtain ⟨a,b,different,gone⟩ := complete
    have pair (i : Fin 6) : (∃ j : Fin 5,j.castSucc=i) ∨ i=5 := by
      by_cases small : i.val<5
      · exact Or.inl ⟨⟨i.val,small⟩,Fin.ext rfl⟩
      exact Or.inr (Fin.ext (by have := i.isLt;omega))
    have lost : ∃ i : Fin 5,v i≤4 := by
      rcases pair a with ⟨i,rfl⟩|rfl
      · have bound := one_short G Q i.castSucc b different gone
        exact ⟨i,by change contacts Q (Q.vertex i.castSucc)≤4;omega⟩
      rcases pair b with ⟨i,rfl⟩|rfl
      · have bound := one_short G Q i.castSucc 5 different.symm (fun e=>gone e.symm)
        exact ⟨i,by change contacts Q (Q.vertex i.castSucc)≤4;omega⟩
      exact (different rfl).elim
    obtain ⟨i,bad⟩ := lost
    have weakened (j : Fin 5) : v j ≤ (if j=i then 4 else 5) := by
      split_ifs with same
      · simpa [same] using bad
      exact cap j
    have sumWeak := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun j _=>weakened j)
    have values : ∀ i : Fin 5,(∑ j : Fin 5, if j=i then 4 else 5)=24 := by decide +kernel
    rw [values] at sumWeak
    omega
  have cardKeep : Fintype.card {a : Fin 6×Fin 6 // a.1<a.2 ∧ keep a=true}=10 := by decide +kernel
  rw [cardKeep] at outer
  omega

#print axioms recruit
end Erdos556External.C33PrefixFanRecruit
end

-- C33WeakDetourData
section
namespace Erdos556External.C33WeakDetourData
open C32WeakDetourData
open scoped BigOperators
set_option autoImplicit false

def charge (k : Nat) : Nat :=
  if k=5 then 29 else if k=6 then 52 else if k=7 then 75 else 0

theorem charge_le (k : Nat) {δ surplus : Nat} (stock : 23≤δ) (credit : 29≤δ+surplus)
    (heavier : 52≤2*δ+surplus) : charge k≤(k-4)*δ+surplus := by
  unfold charge
  split_ifs with five six seven
  · subst k
    omega
  · subst k
    omega
  · subst k
    omega
  omega

def rangeGuard {q : Nat} (p weight : Nat) (W : Plan q) : Prop :=
  W.carrier.length+W.detached.length*((p+2)/2)+weight <
    charge (W.carried.length+W.detached.length)+q+2+3+
      (p+W.carrier.length)/(W.carried.length+1)

instance {q : Nat} (p weight : Nat) (W : Plan q) : Decidable (rangeGuard p weight W) := by
  unfold rangeGuard
  infer_instance

def Extra {q : Nat} (S : State q) (W : Plan q) : Prop :=
  let weight := coreCharge S W+(∑ j : Fin 3,tagCharge S W j)
  ∀ p : Fin 31,16≤p.val → rangeGuard p.val weight W

instance {q : Nat} (S : State q) (W : Plan q) : Decidable (Extra S W) := by
  unfold Extra
  infer_instance

def Certificate {q : Nat} (B C : Finset (Core q)) : Prop :=
  ∃ a : Core q,a∉B ∧ a∉C ∧
    ((∃ route,Direct ⟨B,C,a⟩ route) ∨ (∃ W,Verified ⟨B,C,a⟩ W ∧ Extra ⟨B,C,a⟩ W))

def Checks {q : Nat} (B C : Finset (Core q)) : Option (Step q)→Prop
  | none => False
  | some (.direct _ _) => True
  | some (.pay a w) => Extra ⟨B,C,a⟩ w

instance {q : Nat} (B C : Finset (Core q)) (choice : Option (Step q)) :
    Decidable (Checks B C choice) := by
  cases choice with
  | none => exact instDecidableFalse
  | some c => cases c <;> unfold Checks <;> infer_instance

theorem certificate {q : Nat} (B C : Finset (Core q)) (choice : Option (Step q))
    (old : Accepts B C choice) (proof : Checks B C choice) : Certificate B C := by
  cases choice with
  | none => exact old.elim
  | some choice => cases choice with
    | direct a route => exact ⟨a,old.1,old.2.1,.inl ⟨route,old.2.2⟩⟩
    | pay a plan => exact ⟨a,old.1,old.2.1,.inr ⟨plan,old.2.2,proof⟩⟩

end Erdos556External.C33WeakDetourData
end

-- C33WeakDetourTransport
section
namespace Erdos556External.C33WeakDetourTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute C32WeakDetourData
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

private theorem anchorNeighbor {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 23≤δ) (roof : p≤30) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Core q)
    (avoidB : ¬G.Adj (Q.vertex i) b.val.val) (avoidC : ¬G.Adj (Q.vertex i) c.val.val) :
    ∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val := by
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
  by_contra! missing
  have empty : N=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    by_cases sameB : z=b
    · exact avoidB (by simpa [sameB,x] using hit)
    by_cases sameC : z=c
    · exact avoidC (by simpa [sameC,x] using hit)
    exact missing z sameB sameC hit
  rw [empty,Finset.card_empty] at lower
  omega

private def tagsOf {Z : Type u} (b c z : Z) (i : Fin 3) : Z :=
  if i=0 then b else if i=1 then c else z

private theorem cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

private theorem tagsInj {Z : Type u} (b c z : Z) (bc : b≠c) (zb : z≠b) (zc : z≠c) :
    Function.Injective (tagsOf b c z) := by
  intro i j same
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> simp_all [tagsOf]

theorem exclude {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 23≤δ) (credit : 29≤δ+surplus) (heavy : 52≤2*δ+surplus) (long : 16≤p) (roof : p≤30) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (B C : Finset (Core q)) (toB : ∀ i, i∈B ↔ G.Adj (Q.vertex i) b.val.val)
    (toC : ∀ i, i∈C ↔ G.Adj (Q.vertex i) c.val.val) (result : C33WeakDetourData.Certificate B C) : False := by
  classical
  obtain ⟨a,noB,noC,result⟩ := result
  obtain ⟨z,zb,zc,anchor⟩ := anchorNeighbor G minimum stock roof small P Q apart standard b c a
    (fun h=>noB ((toB a).mpr h)) (fun h=>noC ((toC a).mpr h))
  let S : State q := ⟨B,C,a⟩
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
    · simp [cross,S] at hit
      simpa [tags,tagsOf] using (toB x).mp hit
    · simp [cross,S] at hit
      simpa [tags,tagsOf] using (toC x).mp hit
    simp [cross,S] at hit
    subst x
    simpa [tags,tagsOf] using anchor
  have upperCross (x : Core q) (y : Fin 3) (hit : G.Adj (Q.vertex x) (tags y).val.val) :
      (decide (y=2) || cross S x y)=true := by
    rcases cases3 y with rfl|rfl|rfl
    · have inside := (toB x).mpr (by simpa [tags,tagsOf] using hit)
      simp [cross,S,inside]
    · have inside := (toC x).mpr (by simpa [tags,tagsOf] using hit)
      simp [cross,S,inside]
    simp
  have knownSound (i j : Label q) (h : known S i j=true) : G.Adj (label i) (label j) := by
    revert h
    refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ i
    · intro x
      refine Fin.addCases (m:=q+1) (n:=3) ?_ ?_ j
      · intro y hit
        rw [coreLabel,coreLabel]
        simp only [known,Fin.addCases_left,decide_eq_true_eq] at hit
        rcases hit with next|prev
        · exact successor G Q x y next
        exact (successor G Q y x prev).symm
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
  obtain ⟨base,numerical⟩ := verified
  obtain ⟨carrierCount,rowCount,_,rowIdentity,walk,subset,shares,absent,_⟩ := base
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
  have exactGuard := numerical (⟨p,by omega⟩ : Fin 31) long
  change C33WeakDetourData.rangeGuard p (coreCharge S W+∑ j,tagCharge S W j) W at exactGuard
  unfold C33WeakDetourData.rangeGuard at exactGuard
  rw [size,←Nat.add_assoc p n 1] at exactGuard
  have payment := C33WeakDetourData.charge_le (W.carried.length+W.detached.length) stock credit heavy
  exact C47CarrierCharge.impossible G minimum margin rowCount P Q apart standard row tags onceTags
    shared T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) (by omega)

#print axioms exclude
end Erdos556External.C33WeakDetourTransport
end

-- C33WeakDetour
section
namespace Erdos556External.C33WeakDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C32WeakDetourData
open scoped Classical
set_option autoImplicit false
universe u

def Selector (q : Nat) : Prop :=
  ∀ B C : Finset (Core q),ValidProfile B→ValidProfile C→eligible B C→C33WeakDetourData.Certificate B C

theorem extend {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (qLo : 5≤q) (qHi : q≤6) (catalog : Selector q)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 23≤δ) (credit : 29≤δ+surplus) (heavy : 52≤2*δ+surplus)
    (long : 16≤p) (roof : p≤30) (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) : Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  obtain ⟨i,j,far,b,c,different,bi,bj,ci,cj⟩ :=
    C33PrefixFanRecruit.recruit qLo qHi G minimum margin stock credit long P Q apart standard detour
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  let tagset (z : Exterior P Q apart) : Finset (Core q) :=
    (Finset.univ : Finset (Core q)).filter (fun k=>G.Adj (Q.vertex k) z.val.val)
  have actual (z : Exterior P Q apart) (k : Core q) :
      k∈tagset z ↔ G.Adj (Q.vertex k) z.val.val := by simp [tagset]
  have separated : i.castSucc≠j.castSucc := by
    intro eq
    have same := congrArg (fun k : Core q=>k.val) eq
    change i.val=j.val at same
    omega
  have two (z : Exterior P Q apart)
      (izh : G.Adj (Q.vertex i.castSucc) z.val.val) (jzh : G.Adj (Q.vertex j.castSucc) z.val.val) :
      ({i.castSucc,j.castSucc} : Finset (Core q))⊆tagset z := by
    intro k belongs
    rcases Finset.mem_insert.mp belongs with same|last
    · rw [same]
      exact (actual z _).mpr izh
    rw [Finset.mem_singleton.mp last]
    exact (actual z _).mpr jzh
  have valid (z : Exterior P Q apart)
      (izh : G.Adj (Q.vertex i.castSucc) z.val.val) (jzh : G.Adj (Q.vertex j.castSucc) z.val.val) :
      ValidProfile (tagset z) := by
    have ordered : 2≤(tagset z).card := by
      have count := Finset.card_le_card (two z izh jzh)
      simpa [separated] using count
    have bound := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift z.val z.property
    change 2*contacts Q z.val.val≤q+2 at bound
    have same : contacts Q z.val.val=(tagset z).card := by
      change Fintype.card {a : Core q // G.Adj z.val.val (Q.vertex a)}=(tagset z).card
      rw [←Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun a=>⟨a.val,(actual z _).mpr a.property.symm⟩
          invFun := fun a=>⟨a.val,((actual z _).mp a.property).symm⟩
          left_inv := fun _=>rfl
          right_inv := fun _=>rfl }
    rw [same] at bound
    refine ⟨ordered,bound,?_⟩
    intro x hx y hy next
    exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ edge=>edge.symm)
      T z.val z.property x y next ((actual z x).mp hx).symm ((actual z y).mp hy).symm)
  have common : eligible (tagset b) (tagset c) := by
    have incl : ({i.castSucc,j.castSucc} : Finset (Core q))⊆
        ((tagset b∩tagset c).filter fun k=>k.val<q) := by
      intro k present
      have inside : k.val<q := by
        rcases Finset.mem_insert.mp present with same|last
        · rw [same]
          exact i.isLt
        rw [Finset.mem_singleton.mp last]
        exact j.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨two b bi bj present,two c ci cj present⟩,inside⟩
    unfold eligible
    simpa [separated] using Finset.card_le_card incl
  exact C33WeakDetourTransport.exclude G minimum margin stock credit heavy long roof qHi P Q apart standard detour b c
    different (tagset b) (tagset c) (actual b) (actual c) (catalog _ _ (valid b bi bj) (valid c ci cj) common)

#print axioms extend
end Erdos556External.C33WeakDetour
end
