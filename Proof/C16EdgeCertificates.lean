module
import all C32WeakDetourData
import all C30CarrierCharge
import all C32Q5Certificates

namespace Erdos556External.C16WeakDetourData
open Odd35LocalRoute Odd35LowData
open C32WeakDetourData (Core Label Plan headLabel tailLabel eligible ValidProfile)
open scoped BigOperators
set_option autoImplicit false

structure State (q : Nat) where
  first : Finset (Core q)
  second : Finset (Core q)
  anchor : Option (Core q)
  star : Option (Core q × Core q)
  yes : List (Label q × Label q)
  no : List (Label q × Label q)

def cross {q : Nat} (S : State q) (a : Core q) (b : Fin 3) : Bool :=
  if b=0 then decide (a∈S.first)
  else if b=1 then decide (a∈S.second)
  else decide (some a=S.anchor)

def ray {q : Nat} (S : State q) (a b : Core q) : Bool :=
  match S.star with
  | some (x,d) => decide (a=x ∧ b≠x ∧ b≠d)
  | none => false

def lower {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a.val+1=b.val ∨ b.val+1=a.val ∨ ray S a b=true ∨ ray S b a=true)) (cross S a) j)
    (fun b => Fin.addCases (fun a=>cross S a b) (fun _=>false) j) i

def upper {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a≠b)) (fun b=>decide (b=2) || cross S a b) j)
    (fun b => Fin.addCases (fun a=>decide (b=2) || cross S a b) (fun a=>decide (a≠b)) j) i

def known {q : Nat} (S : State q) (i j : Label q) : Bool :=
  lower S i j || S.yes.any (fun e => sameEdge i j e.1 e.2)

def possible {q : Nat} (S : State q) (i j : Label q) : Bool :=
  upper S i j && !(S.no.any (fun e => sameEdge i j e.1 e.2))

def Direct {q : Nat} (S : State q) (r : List (Label q)) : Prop :=
  Detour (q:=q) (headLabel q) (tailLabel q) r (fun i j=>known S i j=true)

instance {q : Nat} (S : State q) (r : List (Label q)) : Decidable (Direct S r) := by
  unfold Direct
  infer_instance

def gain {q : Nat} (S : State q) (x y : Label q) : Option (Label q)→Option (Label q)→Prop
  | some i,some j => known S i j=true
  | some i,none | none,some i => i=x ∨ i=y
  | none,none => False

instance {q : Nat} (S : State q) (x y : Label q) (a b : Option (Label q)) :
    Decidable (gain S x y a b) := by
  cases a <;> cases b <;> unfold gain <;> infer_instance

def counted {q : Nat} (S : State q) (W : Plan q) (i j : Label q) : Bool :=
  possible S i j && !(W.exclusions.any fun s=>sameEdge i j s.1.1 s.1.2)

def coreCharge {q : Nat} (S : State q) (W : Plan q) : Nat :=
  ∑ i : Fin (W.carried.length+W.detached.length),
    Fintype.card {j : Core q // counted S W (W.row i) (Fin.castAdd 3 j)=true}

def tagCharge {q : Nat} (S : State q) (W : Plan q) (j : Fin 3) : Nat :=
  Fintype.card {i : Fin (W.carried.length+W.detached.length) //
    counted S W (W.row i) (Fin.natAdd (q+1) j)=true}

def charge (k : Nat) : Nat :=
  if k=5 then 15 else if k=6 then 27 else if k=7 then 38 else 0

theorem charge_le (k : Nat) {δ surplus : Nat} (stock : 11≤δ) (credit : 15≤δ+surplus)
    (heavy : 27≤2*δ+surplus) : charge k≤(k-4)*δ+surplus := by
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

def Verified {q : Nat} (S : State q) (W : Plan q) : Prop :=
  4≤W.carried.length ∧ 4≤W.carried.length+W.detached.length ∧
  W.carried.length+W.detached.length≤7 ∧
  Function.Injective W.row ∧
  Chain (headLabel q) W.carrier (fun i j=>known S i j=true) ∧
  (∀ i : Fin W.carried.length, W.carrier.contains (W.on i)=true) ∧
  (∀ i j, i≠j → Detour (q:=q) (some (headLabel q)) (some (tailLabel q))
    (W.openAt (W.row i) (W.row j)) (gain S (W.row i) (W.row j))) ∧
  (W.exclusions.all fun a=>decide (Detour (q:=q) (headLabel q) (tailLabel q) a.2
    (fun i j=>known S i j=true ∨ sameEdge i j a.1.1 a.1.2=true)))=true ∧
  let weight := coreCharge S W+(∑ j : Fin 3,tagCharge S W j)
  ∀ p : Fin 14, 10≤p.val → rangeGuard p.val weight W

instance {q : Nat} (S : State q) (W : Plan q) : Decidable (Verified S W) := by
  unfold Verified rangeGuard Function.Injective
  infer_instance

def PaidOrDirect {q : Nat} (S : State q) : Prop :=
  (∃ route,Direct S route) ∨ ∃ W,Verified S W

inductive Payment (q : Nat)
  | direct (route : List (Label q))
  | pay (plan : Plan q)

def Payment.Checks {q : Nat} (S : State q) : Payment q → Prop
  | .direct r => Direct S r
  | .pay w => Verified S w

instance {q : Nat} (S : State q) (step : Payment q) : Decidable (step.Checks S) := by
  cases step <;> unfold Payment.Checks <;> infer_instance

theorem Payment.sound {q : Nat} {S : State q} {step : Payment q} (ok : step.Checks S) : PaidOrDirect S := by
  cases step with
  | direct route => exact Or.inl ⟨route,ok⟩
  | pay plan => exact Or.inr ⟨plan,ok⟩


inductive Tree (q : Nat)
  | leaf (step : Payment q)
  | fork (a b : Label q) (positive negative : Tree q)

def Tree.test {q : Nat} (S : State q) : Tree q → Bool
  | .leaf step => decide (step.Checks S)
  | .fork a b l r => l.test {S with yes := (a,b)::S.yes} &&
      r.test {S with no := (a,b)::S.no}

def tagEdge (q : Nat) (i j : Fin 3) : Label q × Label q :=
  (Fin.natAdd (q+1) i, Fin.natAdd (q+1) j)


def firstTag {q : Nat} (B C : Finset (Core q)) : State q :=
  ⟨B,C,none,none,[tagEdge q 0 2],[]⟩

def arc {q : Nat} (i j : Core q) : Label q × Label q := (Fin.castAdd 3 i, Fin.castAdd 3 j)

structure Hard (q : Nat) where
  a : Core q
  d : Core q
  first : Finset (Core q)
  last : Finset (Core q)
  start : Tree q
  reach : Core q → Tree q
  finish : Core q → Core q → Tree q

def Hard.checks {q : Nat} (B C : Finset (Core q)) (h : Hard q) : Prop :=
  B.card≤2 ∧ h.a∉B ∧ h.a∉C ∧ h.d∉B ∧ h.d∉C ∧
  3≤h.first.card ∧ h.a∉h.first ∧ 3≤h.last.card ∧ h.d∉h.last ∧
  h.start.test ⟨B,C,some h.a,none,[],[]⟩=true ∧
  ∀ x : Core q, x∈h.first →
    (if x=h.d then (h.reach x).test ⟨B,C,none,none,[arc h.a x,tagEdge q 0 2],[]⟩=true
     else (h.reach x).test ⟨B,C,some h.d,none,[arc h.a x],[]⟩=true ∧
       ∀ y : Core q,y∈h.last → (h.finish x y).test
         ⟨B,C,none,none,[arc h.a x,arc h.d y,tagEdge q 0 2],[]⟩=true)

instance {q : Nat} (B C : Finset (Core q)) (h : Hard q) : Decidable (h.checks B C) := by
  unfold Hard.checks
  infer_instance

inductive Entry (q : Nat)
  | free (t : Tree q)
  | basic (t : Tree q) (r : Tree q)
  | hard (h : Hard q)

def Checks {q : Nat} (B C : Finset (Core q)) : Option (Entry q) → Prop
  | none => False
  | some (.free t) => t.test ⟨B,C,none,none,[],[]⟩=true
  | some (.basic t r) => B.card≤3 ∧ (B.card≤2 ∨ r.test ⟨B,C,none,none,[tagEdge q 0 1],[]⟩=true) ∧
      t.test (firstTag B C)=true
  | some (.hard h) => h.checks B C

instance {q : Nat} (B C : Finset (Core q)) (e : Option (Entry q)) : Decidable (Checks B C e) := by
  cases e with
  | none => exact instDecidableFalse
  | some x => cases x <;> unfold Checks <;> infer_instance

def Certificate {q : Nat} (B C : Finset (Core q)) : Prop := ∃ e, Checks B C (some e)
theorem certificate {q : Nat} {B C : Finset (Core q)} {entry : Option (Entry q)}
    (h : Checks B C entry) : Certificate B C := by
  cases entry with
  | none => exact h.elim
  | some e => exact ⟨e,h⟩

end Erdos556External.C16WeakDetourData

namespace Erdos556External.C16WeakDetourTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute C16WeakDetourData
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
    (stock : 11≤δ) (credit : 15≤δ+surplus) (heavy : 27≤2*δ+surplus) (long : 10≤p) (roof : p≤13)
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
  have exactGuard := numerical (⟨p,by omega⟩ : Fin 14) long
  change C16WeakDetourData.rangeGuard p (coreCharge S W+∑ j,tagCharge S W j) W at exactGuard
  unfold C16WeakDetourData.rangeGuard at exactGuard
  dsimp only [n] at size
  change W.carrier.length=n+1 at size
  rw [size,←Nat.add_assoc p n 1] at exactGuard
  have payment := C16WeakDetourData.charge_le (W.carried.length+W.detached.length) stock credit heavy
  exact C30CarrierCharge.impossible G minimum margin rowCount P Q apart standard row tags onceTags
    shared T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) (by omega)

#print axioms excludeUsing
end Erdos556External.C16WeakDetourTransport

namespace Erdos556External.C16WeakDetourExclusion
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open C32WeakDetourData (Core Label)
open PathDoubleSweep (contacts)
open C16WeakDetourData C16WeakDetourTransport
open scoped Classical
set_option autoImplicit false
universe u

theorem anchor_or_meets {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 11≤δ) (roof : p≤13) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Core q)
    (D : Finset (Core q)) (large : 3≤D.card) (avoid : i∉D)
    (avoidB : ¬G.Adj (Q.vertex i) b.val.val) (avoidC : ¬G.Adj (Q.vertex i) c.val.val) :
    (∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val) ∨
    (∃ j : Core q,j∈D ∧ G.Adj (Q.vertex i) (Q.vertex j)) := by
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

  let T := (Finset.univ : Finset (Core q)).filter (fun j=> G.Adj (Q.vertex i) (Q.vertex j))
  have amount : contacts Q x.val=T.card := Fintype.card_subtype _
  have many : 4≤T.card := by omega
  by_contra! miss
  have dis : Disjoint T D :=
    Finset.disjoint_left.mpr (fun j hj dj=>miss j dj (Finset.mem_filter.mp hj).2)
  have away : i∉T∪D := by
    intro h
    rcases Finset.mem_union.mp h with t|d
    · exact G.irrefl (Finset.mem_filter.mp t).2
    exact avoid d
  have bound := Finset.card_le_univ (insert i (T∪D))
  rw [Finset.card_insert_of_notMem away, Finset.card_union_of_disjoint dis, Fintype.card_fin] at bound
  omega

theorem neighbor {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 11≤δ) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart)
    (B : Finset (Core q)) (toB : ∀ i, i∈B ↔ G.Adj (Q.vertex i) b.val.val) (cap : B.card≤3) :
    (∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj b.val.val z.val.val) ∨
    (B.card=3 ∧ G.Adj b.val.val c.val.val) := by
  classical
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj b.val.val z.val.val)
  have main := BicycleLengthBound.contacts_sparse G P standard b.val.val b.val.property
  have lower := minimum b.val.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart b.val,
    exterior_rows G P Q apart (fun _=>b.val) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj b.val.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  have amount : contacts Q b.val.val=B.card := by
    change Fintype.card {a : Core q // G.Adj b.val.val (Q.vertex a)}=B.card
    rw [←Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun a=>⟨a.val,(toB _).mpr a.property.symm⟩
        invFun := fun a=>⟨a.val,((toB _).mp a.property).symm⟩
        left_inv := fun _=>rfl
        right_inv := fun _=>rfl }
  by_cases found : ∃ z : Z,z≠b ∧ z≠c ∧ G.Adj b.val.val z.val.val
  · exact Or.inl found
  right
  push Not at found
  have singleton (z : Z) (mem : z∈N) : z=c := by
    have hit := (Finset.mem_filter.mp mem).2
    by_contra ne
    exact found z (fun same=>G.irrefl (same ▸ hit)) ne hit
  have limit : N.card≤1 := by
    have sub : N⊆{c} := fun z hz=>Finset.mem_singleton.mpr (singleton z hz)
    simpa using Finset.card_le_card sub
  obtain ⟨z,mem⟩ := Finset.card_pos.mp (show 0<N.card by omega)
  have same := singleton z mem
  subst z
  exact ⟨by omega,(Finset.mem_filter.mp mem).2⟩

theorem exclude {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 11≤δ) (credit : 15≤δ+surplus) (heavy : 27≤2*δ+surplus)
    (orderLarge : 31≤Fintype.card V) (long : 10≤p) (roof : p≤13) (small : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (different : b≠c)
    (B C : Finset (Core q)) (toB : ∀ i, i∈B ↔ G.Adj (Q.vertex i) b.val.val)
    (toC : ∀ i, i∈C ↔ G.Adj (Q.vertex i) c.val.val) (result : Certificate B C) : False := by
  classical
  let Z := Exterior P Q apart
  have enough : 3≤Fintype.card Z := by
    have sum := split_order G P Q apart
    change Fintype.card V=p+q+2+Fintype.card Z at sum
    omega
  obtain ⟨aux,auxB,auxC⟩ : ∃ z : Z,z≠b ∧ z≠c := by
    by_contra! absent
    have included : (Finset.univ : Finset Z) ⊆ {b,c} := by
      intro z _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      by_contra! no
      exact no.2 (absent z no.1)
    have size := Finset.card_le_card included
    rw [Finset.card_univ] at size
    have cardPair : ({b,c} : Finset Z).card=2 := by simp [different]
    omega


  have run (z : Z) (zb : z≠b) (zc : z≠c) (atQ : Option (Core q)) (pos : List (Label q × Label q))
      (edge : ∀ i,some i=atQ → G.Adj (Q.vertex i) z.val.val)
      (facts : ∀ e ∈ pos, G.Adj (model Q b c z e.1) (model Q b c z e.2))
      (t : Tree q) (ht : t.test ⟨B,C,atQ,none,pos,[]⟩=true) : False := by
    exact excludeUsing G minimum margin stock credit heavy long roof P Q apart standard detour
      b c z different zb zc ⟨B,C,atQ,none,pos,[]⟩ toB toC edge (by simp [ray])
        ⟨facts,by simp⟩ t ht
  have anchor {i : Core q} {z : Z} (e : G.Adj (Q.vertex i) z.val.val)
      (j : Core q) (same : some j=some i) : G.Adj (Q.vertex j) z.val.val :=
    (Option.some.inj same).symm ▸ e
  obtain ⟨entry,h⟩ := result
  cases entry with
  | free t =>
    exact run aux auxB auxC none [] (by simp) (by simp) t h
  | basic t r =>
    unfold Checks at h
    rcases neighbor G minimum stock roof P Q apart standard b c B toB h.1 with ⟨z,zb,zc,hz⟩|⟨three,bc⟩
    · exact run z zb zc none [tagEdge q 0 2] (by simp)
        (by simpa [tagEdge,model,tagsOf] using hz) t h.2.2
    exact run aux auxB auxC none [tagEdge q 0 1] (by simp)
      (by simpa [tagEdge,model,tagsOf] using bc) r (h.2.1.resolve_left (by omega))
  | hard d =>
    unfold Checks Hard.checks at h
    obtain ⟨few,ab,ac,db,dc,l₁,n₁,l₂,n₂,initial,later⟩ := h
    rcases anchor_or_meets G minimum stock roof small P Q apart standard b c d.a d.first l₁ n₁
        (fun e=>ab ((toB d.a).mpr e)) (fun e=>ac ((toC d.a).mpr e)) with ⟨z,zb,zc,za⟩|⟨x,hx,ax⟩
    · exact run z zb zc (some d.a) [] (anchor za) (by simp) d.start initial
    have step := later x hx
    rcases neighbor G minimum stock roof P Q apart standard b c B toB (by omega) with ⟨z,zb,zc,hz⟩|⟨three,_⟩
    · by_cases eq : x=d.d
      · rw [if_pos eq] at step
        exact run z zb zc none [arc d.a x,tagEdge q 0 2] (by simp)
          (by simp [arc,tagEdge,model,tagsOf,ax,hz]) (d.reach x) step
      rw [if_neg eq] at step
      rcases anchor_or_meets G minimum stock roof small P Q apart standard b c d.d d.last l₂ n₂
          (fun e=>db ((toB d.d).mpr e)) (fun e=>dc ((toC d.d).mpr e)) with ⟨w,wb,wc,wd⟩|⟨y,hy,dy⟩
      · exact run w wb wc (some d.d) [arc d.a x] (anchor wd)
          (by simp [arc,model,ax]) (d.reach x) step.1
      exact run z zb zc none [arc d.a x,arc d.d y,tagEdge q 0 2] (by simp)
        (by simp [arc,tagEdge,model,tagsOf,ax,dy,hz]) (d.finish x y) (step.2 y hy)
    omega

#print axioms exclude
end Erdos556External.C16WeakDetourExclusion

namespace Erdos556External.C16Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C16WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row0 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.free (.fork 1 4 (.leaf (.pay ⟨[1, 3, 4, 5, 6],[7],[1, 0, 6, 2, 3, 4, 5],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 6,some 2,some 3,some 4,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 6,some 2,some 1,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 4,some 3,some 2,some 6,none,some 5]),((5,7),[some 0,some 1,some 4,some 3,some 2,some 7,none,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 1,some 4,some 5])],[((1,3),[0, 6, 2, 1, 3, 4, 5]),((3,5),[0, 6, 2, 1, 4, 3, 5]),((1,5),[0, 6, 2, 3, 4, 1, 5]),((6,7),[0, 6, 7, 2, 1, 4, 5])]⟩)) (.fork 4 8 (.leaf (.pay ⟨[2, 3, 6, 7, 8],[],[6, 0, 7, 2, 3, 4, 8],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 6,none,some 8,some 4,some 5]),((7,8),[some 0,some 1,some 2,some 7,none,some 8,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 8, 5]),((3,8),[0, 1, 2, 3, 8, 4, 5]),((6,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 7, 8, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((1,8),[0, 6, 2, 1, 8, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 1 5 (.leaf (.pay ⟨[1, 3, 4, 6, 7],[],[1, 5, 4, 3, 2, 6, 0, 7],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 1,some 5])],[((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[1, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])],[((3,8),[0, 1, 2, 8, 3, 4, 5]),((1,8),[0, 1, 8, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((6,8),[0, 6, 8, 2, 3, 4, 5]),((7,8),[0, 7, 8, 2, 3, 4, 5])]⟩)) (.fork 3 5 (.leaf (.pay ⟨[1, 2, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 3,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 3,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 3,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])],[((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 0 8 (.leaf (.pay ⟨[1, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])],[((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[1, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])],[((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((3,8),[0, 6, 2, 1, 8, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 3 8 (.leaf (.pay ⟨[1, 2, 6, 7],[8],[1, 0, 6, 2, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5]),((6,8),[some 0,some 6,none,some 8,some 3,some 4,some 5]),((7,8),[some 0,some 7,none,some 8,some 3,some 4,some 5])],[((6,8),[0, 1, 2, 6, 8, 3, 4, 5]),((7,8),[0, 1, 2, 7, 8, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 6 8 (.leaf (.pay ⟨[1, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])],[((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((7,8),[0, 6, 8, 7, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((1,3),[some 0,some 6,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 2,some 3,some 4,some 5])],[((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)))))))))))) else
  if j.val=6 then some (.free (.fork 1 8 (.leaf (.pay ⟨[3, 4, 5, 6, 7],[],[3, 2, 6, 0, 7, 4, 5],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 7,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((5,6),[some 0,some 7,some 4,some 3,some 2,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,5),[0, 1, 2, 7, 4, 3, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((3,8),[0, 1, 8, 3, 2, 7, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((4,8),[0, 6, 2, 1, 8, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((5,8),[0, 7, 4, 3, 2, 1, 8, 5])]⟩)) (.leaf (.pay ⟨[1, 3, 4, 5, 6],[7],[1, 0, 6, 2, 3, 4, 5],[((1,3),[some 0,some 1,none,some 3,some 2,some 7,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 7,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((5,6),[some 0,some 7,some 4,some 3,some 2,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,5),[0, 1, 2, 7, 4, 3, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5])]⟩)))) else
  if j.val=10 then some (.free (.fork 0 3 (.leaf (.pay ⟨[1, 2, 3, 4, 6, 7],[],[1, 0, 3, 4, 5, 7, 2, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 7,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 7,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 3,some 4,none,some 2,some 7,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 7, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[3, 4, 6, 7],[8],[3, 4, 5, 7, 0, 6],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 2,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 6,some 2,some 1,some 8,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 2,some 7,some 5]),((7,8),[some 0,some 6,some 2,some 1,some 8,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 7, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 7, 5]),((4,8),[0, 1, 8, 4, 3, 2, 7, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 3, 4, 6, 7],[],[1, 0, 6, 2, 3, 4, 5, 7],[((1,3),[some 0,some 1,none,some 3,some 2,some 7,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 7,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 7, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩))))) else
  none

private theorem checked0 : ∀ j : Fin 14, eligible (profile 0) (profile j) →
    Checks (profile 0) (profile j) (row0 j) := by decide +kernel

theorem choose0 (j : Fin 14) (h : eligible (profile 0) (profile j)) :
    Certificate (profile 0) (profile j) := certificate (checked0 j h)

private def row1 (j : Fin 14) : Option (Entry 5) :=
  if j.val=1 then some (.free (.fork 2 4 (.leaf (.pay ⟨[1, 4, 5, 6, 7],[],[5, 4, 2, 1, 0, 6, 3, 7],[((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 2,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 2,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 2,some 4,some 5])],[((1,3),[0, 6, 3, 1, 2, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((1,5),[0, 6, 3, 4, 2, 1, 5]),((6,7),[0, 6, 7, 3, 2, 4, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[1, 4, 5, 6, 8],[],[5, 4, 3, 6, 0, 1, 2, 8],[((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,8),[some 0,some 1,some 2,some 8,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,8),[some 0,some 6,some 3,some 2,some 8,none,some 5]),((6,8),[some 0,some 6,none,some 8,some 2,some 3,some 4,some 5])],[((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 3, 4, 5]),((7,8),[0, 1, 2, 8, 7, 3, 4, 5]),((1,8),[0, 1, 8, 2, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((4,8),[0, 6, 3, 2, 8, 4, 5])]⟩)) (.fork 1 5 (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[2, 1, 5, 4, 3, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 2,some 1,some 5])],[((1,4),[0, 6, 3, 2, 1, 4, 5]),((6,7),[0, 6, 7, 3, 2, 1, 5])]⟩)) (.fork 1 3 (.leaf (.pay ⟨[1, 2, 4, 5, 6],[7],[2, 1, 0, 6, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 1,none,some 4,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 6,some 3,some 1,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 4,some 5])],[((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) (.fork 2 5 (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[1, 2, 5, 4, 3, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 2,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 2,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 2,some 5])],[((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) (.fork 5 8 (.leaf (.pay ⟨[1, 2, 6, 7],[4],[1, 2, 3, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 4,some 5]),((6,4),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((7,4),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 5]),((6,8),[0, 1, 2, 3, 6, 8, 5]),((7,8),[0, 1, 2, 3, 7, 8, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((1,8),[0, 6, 3, 2, 1, 8, 5])]⟩)) (.fork 6 7 (.leaf (.pay ⟨[1, 2, 4, 5, 6],[],[2, 1, 0, 6, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 6,some 7,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5])],[((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[1, 2, 6, 7],[4],[1, 2, 3, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 4,some 5]),((6,4),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((7,4),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5])],[((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((4,8),[0, 6, 3, 2, 1, 8, 4, 5])]⟩)) (.fork 4 8 (.leaf (.pay ⟨[1, 2, 6, 7],[4],[1, 2, 3, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 4,some 5]),((6,4),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((7,4),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5])],[((6,8),[0, 1, 2, 3, 6, 8, 4, 5]),((7,8),[0, 1, 2, 3, 7, 8, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 6, 7],[4],[1, 2, 3, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 3,some 2,some 1,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 6,some 3,some 2,none,some 4,some 5]),((6,7),[some 0,some 6,none,some 7,some 3,some 4,some 5]),((6,4),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((7,4),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5])],[((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)))))))))))) else
  if j.val=12 then some (.free (.fork 1 3 (.leaf (.pay ⟨[1, 2, 4, 5, 6, 7],[],[1, 2, 3, 4, 5, 7, 0, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 5]),((2,5),[some 0,some 6,some 3,some 1,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[1, 4, 5, 6, 7],[],[1, 0, 6, 3, 4, 5, 7],[((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((4,8),[0, 1, 8, 4, 3, 7, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((5,8),[0, 6, 3, 2, 1, 8, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[1, 2, 3, 4, 5, 7, 0, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩))))) else
  none

private theorem checked1 : ∀ j : Fin 14, eligible (profile 1) (profile j) →
    Checks (profile 1) (profile j) (row1 j) := by decide +kernel

theorem choose1 (j : Fin 14) (h : eligible (profile 1) (profile j)) :
    Certificate (profile 1) (profile j) := certificate (checked1 j h)

private def row2 (j : Fin 14) : Option (Entry 5) :=
  if j.val=2 then some (.free (.fork 5 8 (.leaf (.pay ⟨[2, 3, 4, 6, 8],[7],[2, 1, 6, 3, 4, 5, 8],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 6,some 3,some 2,none,some 8,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 5]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,8),[some 0,some 1,some 2,some 3,some 4,none,some 8,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 3,some 6,none,some 8,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5]),((8,7),[some 0,some 1,some 2,some 3,some 7,none,some 8,some 5])],[((4,8),[0, 1, 2, 3, 4, 8, 5]),((6,8),[0, 1, 2, 3, 6, 8, 5]),((7,8),[0, 1, 2, 3, 7, 8, 5]),((2,4),[0, 1, 6, 3, 2, 4, 5]),((2,8),[0, 1, 6, 3, 2, 8, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 2 5 (.leaf (.pay ⟨[2, 4, 5, 6, 7],[],[2, 5, 4, 3, 6, 1, 7],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 2,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 2, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 6, 1, 2, 5])]⟩)) (.fork 3 8 (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((4,8),[0, 1, 2, 3, 8, 4, 5]),((2,8),[0, 1, 2, 8, 3, 4, 5]),((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((6,8),[0, 1, 6, 8, 3, 4, 5]),((7,8),[0, 1, 7, 8, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 0 8 (.leaf (.pay ⟨[1, 2, 6, 7],[8],[2, 1, 6, 3, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,8),[some 0,some 8,none,some 1,some 2,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,8),[some 0,some 8,none,some 2,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5]),((6,8),[some 0,some 8,none,some 6,some 3,some 4,some 5]),((7,8),[some 0,some 8,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[2, 3, 6, 7],[8],[2, 1, 6, 3, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 3,some 4,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 4 8 (.leaf (.pay ⟨[2, 3, 6, 7],[8],[2, 1, 6, 3, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5]),((6,8),[some 0,some 1,some 6,none,some 8,some 4,some 5]),((7,8),[some 0,some 1,some 7,none,some 8,some 4,some 5])],[((6,8),[0, 1, 2, 3, 6, 8, 4, 5]),((7,8),[0, 1, 2, 3, 7, 8, 4, 5]),((2,4),[0, 1, 6, 3, 2, 4, 5]),((2,8),[0, 1, 6, 3, 2, 8, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 0 3 (.fork 0 4 (.leaf (.pay ⟨[1, 2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 3,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((6,8),[0, 1, 2, 8, 6, 3, 4, 5]),((7,8),[0, 1, 2, 8, 7, 3, 4, 5]),((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 6 8 (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((7,8),[0, 1, 6, 8, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩))))) (.fork 0 4 (.fork 1 4 (.leaf (.pay ⟨[2, 3, 4, 5, 6],[],[2, 1, 6, 3, 4, 5],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 4,some 1,some 2,some 3,none,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((6,8),[0, 1, 2, 8, 6, 3, 4, 5]),((7,8),[0, 1, 2, 8, 7, 3, 4, 5]),((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 1 5 (.leaf (.pay ⟨[0, 2, 4, 6],[7],[0, 4, 3, 2, 1, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩))))) (.fork 2 8 (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((6,8),[0, 1, 2, 8, 6, 3, 4, 5]),((7,8),[0, 1, 2, 8, 7, 3, 4, 5]),((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.fork 6 8 (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((7,8),[0, 1, 6, 8, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[2, 4, 5, 6],[7],[2, 1, 6, 3, 4, 5],[((2,4),[some 0,some 1,some 6,some 3,some 2,none,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 3,some 4,some 5])],[((2,4),[0, 1, 6, 3, 2, 4, 5]),((6,7),[0, 1, 6, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5])]⟩))))))))))))) else
  if j.val=13 then some (.free (.fork 0 8 (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[2, 1, 6, 3, 4, 5, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 7, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((4,8),[0, 8, 4, 3, 2, 1, 7, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[2, 4, 5, 6, 7],[],[2, 1, 6, 3, 4, 5, 7],[((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((4,8),[0, 1, 8, 4, 3, 7, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 7, 5])]⟩)) (.leaf (.pay ⟨[0, 1, 2, 4, 7],[6],[0, 1, 2, 3, 4, 5, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 7,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 7,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 7,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 6,none,some 4,some 5]),((7,6),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 7, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 7, 5])]⟩))))) else
  none

private theorem checked2 : ∀ j : Fin 14, eligible (profile 2) (profile j) →
    Checks (profile 2) (profile j) (row2 j) := by decide +kernel

theorem choose2 (j : Fin 14) (h : eligible (profile 2) (profile j)) :
    Certificate (profile 2) (profile j) := certificate (checked2 j h)

private def row3 (j : Fin 14) : Option (Entry 5) :=
  if j.val=3 then some (.basic (.fork 2 5 (.leaf (.pay ⟨[1, 2, 3, 7],[8],[1, 2, 3, 4, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 6,some 4,some 3,none,some 1,some 2,some 5]),((1,7),[some 0,some 1,none,some 7,some 4,some 3,some 2,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 2,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,8),[0, 1, 8, 6, 4, 3, 2, 5]),((1,3),[0, 6, 4, 3, 1, 2, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((6,7),[0, 6, 7, 4, 3, 2, 5]),((4,8),[0, 6, 8, 4, 3, 2, 5]),((7,8),[0, 6, 8, 7, 4, 3, 2, 5]),((0,8),[0, 8, 6, 4, 3, 2, 5])]⟩)) (.fork 2 4 (.leaf (.pay ⟨[1, 2, 3, 5, 7],[8],[3, 2, 1, 0, 7, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 2,some 1,none,some 5]),((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 6,some 8,none,some 3,some 2,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((5,8),[some 0,some 1,some 2,some 4,some 6,some 8,none,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((1,8),[0, 6, 8, 1, 2, 3, 4, 5])]⟩)) (.fork 3 5 (.leaf (.pay ⟨[1, 2, 4, 5, 8],[],[1, 2, 3, 5, 4, 6, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 6,some 4,none,some 1,some 2,some 3,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 3,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,8),[some 0,some 6,some 8,none,some 4,some 3,some 5]),((5,8),[some 0,some 7,some 4,some 6,some 8,none,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 3, 5]),((1,8),[0, 1, 8, 6, 4, 3, 5]),((1,4),[0, 6, 4, 1, 2, 3, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((7,8),[0, 6, 8, 7, 4, 3, 5])]⟩)) (.fork 0 2 (.leaf (.pay ⟨[1, 2, 3, 7, 8],[],[1, 2, 3, 4, 7, 0, 6, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 2,some 1,none,some 3,some 4,some 5]),((1,7),[some 0,some 2,some 1,none,some 7,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 2,some 3,none,some 8,some 6,some 4,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,8),[0, 2, 1, 8, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)) (.fork 7 8 (.leaf (.pay ⟨[1, 2, 5, 6, 8],[],[2, 1, 0, 6, 8, 7, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 8,some 7,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,8),[some 0,some 6,some 4,some 7,some 8,none,some 5]),((6,8),[some 0,some 6,none,some 8,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((1,8),[0, 6, 8, 1, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 5, 7],[8],[2, 1, 0, 7, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((5,8),[some 0,some 7,some 4,some 6,some 8,none,some 5]),((7,8),[some 0,some 6,some 8,none,some 7,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 6, 8, 5]),((3,8),[0, 1, 2, 3, 8, 6, 4, 5]),((2,8),[0, 1, 2, 8, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((1,8),[0, 6, 8, 1, 2, 3, 4, 5])]⟩))))))) (.leaf (.direct []))) else
  if j.val=6 then some (.free (.fork 1 8 (.leaf (.pay ⟨[2, 3, 6, 7],[8],[3, 2, 7, 0, 6],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 4,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 7, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 7, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5]),((6,8),[0, 6, 8, 1, 2, 3, 4, 5]),((4,8),[0, 7, 2, 1, 8, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 3, 6, 7],[5],[1, 0, 6, 4, 3, 2, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 7,some 4,some 5]),((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 7,some 4,some 3,none,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((7,5),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((3,5),[0, 1, 2, 7, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((1,3),[0, 1, 3, 2, 7, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)))) else
  none

private theorem checked3 : ∀ j : Fin 14, eligible (profile 3) (profile j) →
    Checks (profile 3) (profile j) (row3 j) := by decide +kernel

theorem choose3 (j : Fin 14) (h : eligible (profile 3) (profile j)) :
    Certificate (profile 3) (profile j) := certificate (checked3 j h)

end Erdos556External.C16Q5Certificates

namespace Erdos556External.C16Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C16WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row4 (j : Fin 14) : Option (Entry 5) :=
  if j.val=4 then some (.free (.fork 0 2 (.leaf (.pay ⟨[1, 2, 3, 5, 6],[],[3, 2, 1, 6, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 2,some 1,none,some 3,some 4,some 5]),((1,5),[some 0,some 2,some 3,some 4,some 6,some 1,none,some 5]),((1,6),[some 0,some 2,some 1,none,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((3,5),[0, 2, 1, 6, 4, 3, 5]),((6,7),[0, 2, 1, 6, 7, 4, 5]),((1,3),[0, 2, 3, 1, 6, 4, 5]),((1,5),[0, 2, 3, 4, 6, 1, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)) (.fork 3 5 (.leaf (.pay ⟨[0, 2, 3, 4, 6],[],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 3,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,4),[some 0,none,some 4,some 6,some 1,some 2,some 3,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 3,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5])],[((2,4),[0, 1, 6, 4, 2, 3, 5]),((2,5),[0, 1, 6, 4, 3, 2, 5]),((6,7),[0, 1, 6, 7, 4, 3, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((0,4),[0, 4, 6, 1, 2, 3, 5])]⟩)) (.fork 0 4 (.fork 5 8 (.leaf (.pay ⟨[2, 3, 6, 7],[8],[2, 3, 4, 6, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 4,some 3,some 2,none,some 8,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 7,some 4,some 6,none,some 8,some 5]),((7,8),[some 0,some 1,some 6,some 4,some 7,none,some 8,some 5])],[((6,8),[0, 1, 2, 3, 4, 6, 8, 5]),((7,8),[0, 1, 2, 3, 4, 7, 8, 5]),((4,8),[0, 1, 2, 3, 4, 8, 5]),((2,5),[0, 1, 6, 4, 3, 2, 5]),((2,8),[0, 1, 6, 4, 3, 2, 8, 5]),((3,8),[0, 1, 6, 4, 3, 8, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((1,8),[0, 4, 3, 2, 1, 8, 5])]⟩)) (.fork 6 7 (.leaf (.pay ⟨[2, 3, 5, 6, 7],[],[3, 2, 1, 6, 7, 4, 5],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)) (.fork 0 8 (.leaf (.pay ⟨[2, 3, 6, 7],[5],[2, 3, 4, 6, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,5),[some 0,some 1,some 6,some 4,some 3,some 2,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 6,some 4,some 3,none,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5]),((6,5),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((7,5),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((2,8),[0, 8, 2, 1, 6, 4, 5]),((3,8),[0, 8, 3, 2, 1, 6, 4, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 4, 5]),((7,8),[0, 1, 2, 8, 7, 4, 5]),((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)) (.fork 3 8 (.leaf (.pay ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((6,8),[0, 1, 2, 3, 8, 6, 4, 5]),((7,8),[0, 1, 2, 3, 8, 7, 4, 5]),((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)) (.fork 6 8 (.leaf (.pay ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((7,8),[0, 1, 6, 8, 7, 4, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)) (.leaf (.pay ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)))))))) (.fork 2 8 (.leaf (.pay ⟨[0, 3, 6, 8],[7],[0, 1, 6, 4, 3, 2, 8],[((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 2,some 1,some 6,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 8,none,some 3,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 8,none,some 6,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5]),((8,7),[some 0,some 1,some 2,some 8,none,some 7,some 4,some 5])],[((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 4, 5]),((7,8),[0, 1, 2, 8, 7, 4, 5]),((5,8),[0, 1, 6, 4, 3, 2, 8, 5]),((1,8),[0, 1, 8, 2, 3, 4, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((0,8),[0, 8, 2, 1, 6, 4, 5])]⟩)) (.fork 6 7 (.leaf (.pay ⟨[0, 2, 3, 6, 7],[],[0, 1, 2, 3, 4, 6, 7],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)) (.fork 0 8 (.leaf (.pay ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5]),((3,8),[0, 8, 3, 2, 1, 6, 4, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)) (.fork 3 8 (.leaf (.pay ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((6,8),[0, 1, 2, 3, 8, 6, 4, 5]),((7,8),[0, 1, 2, 3, 8, 7, 4, 5]),((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)) (.leaf (.pay ⟨[0, 2, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,2),[some 0,none,some 2,some 1,some 6,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 1,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 6,none,some 7,some 4,some 5])],[((2,5),[0, 1, 6, 4, 3, 2, 5]),((0,3),[0, 3, 2, 1, 6, 4, 5])]⟩)))))))))) else
  none

private theorem checked4 : ∀ j : Fin 14, eligible (profile 4) (profile j) →
    Checks (profile 4) (profile j) (row4 j) := by decide +kernel

theorem choose4 (j : Fin 14) (h : eligible (profile 4) (profile j)) :
    Certificate (profile 4) (profile j) := certificate (checked4 j h)

private def row5 (j : Fin 14) : Option (Entry 5) :=
  if j.val=5 then some (.free (.fork 0 8 (.leaf (.pay ⟨[1, 2, 3, 6, 8],[7],[3, 4, 6, 2, 1, 0, 8],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 8,none,some 1,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,8),[some 0,some 8,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,8),[some 0,some 8,none,some 3,some 2,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,8),[some 0,some 8,none,some 6,some 2,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((8,7),[some 0,some 8,none,some 7,some 2,some 3,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((3,8),[0, 8, 3, 2, 6, 4, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩)) (.fork 0 3 (.leaf (.pay ⟨[0, 1, 3, 6, 7],[],[1, 0, 3, 2, 6, 4, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 3, 4, 6, 2, 1, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[0, 1, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 4, 5]),((7,8),[0, 1, 2, 8, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,8),[0, 1, 8, 2, 3, 4, 5])]⟩)) (.fork 4 8 (.leaf (.pay ⟨[2, 3, 6, 7],[8],[3, 2, 6, 4, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 6,none,some 8,some 4,some 5]),((7,8),[some 0,some 1,some 2,some 7,none,some 8,some 4,some 5])],[((5,8),[0, 1, 2, 3, 4, 8, 5]),((3,8),[0, 1, 2, 3, 8, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((6,8),[0, 1, 2, 6, 8, 4, 5]),((7,8),[0, 1, 2, 7, 8, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[2, 3, 6, 7],[8],[3, 2, 6, 4, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 4,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5])]⟩)) (.fork 5 8 (.leaf (.pay ⟨[3, 4, 6, 7],[8],[3, 2, 6, 4, 7],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 3,none,some 8,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((4,8),[some 0,some 1,some 2,some 3,some 4,none,some 8,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 6,none,some 8,some 5]),((7,8),[some 0,some 1,some 2,some 7,none,some 8,some 5])],[((6,8),[0, 1, 2, 3, 4, 6, 8, 5]),((7,8),[0, 1, 2, 3, 4, 7, 8, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((3,8),[0, 1, 2, 6, 4, 3, 8, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)) (.fork 0 2 (.fork 1 5 (.leaf (.pay ⟨[0, 1, 3, 4, 6],[7],[0, 1, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,4),[some 0,some 2,some 3,some 4,none,some 1,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)) (.fork 3 8 (.leaf (.pay ⟨[1, 2, 6, 7],[8],[1, 2, 6, 4, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 2,some 3,some 8,none,some 6,some 4,some 5]),((7,8),[some 0,some 2,some 3,some 8,none,some 7,some 4,some 5])],[((6,8),[0, 1, 2, 3, 8, 6, 4, 5]),((7,8),[0, 1, 2, 3, 8, 7, 4, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)) (.fork 6 8 (.leaf (.pay ⟨[1, 2, 3, 7],[8],[1, 2, 3, 4, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 6,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 2,none,some 8,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 2,some 3,none,some 8,some 6,some 4,some 5]),((7,8),[some 0,some 2,some 6,some 8,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)) (.leaf (.pay ⟨[0, 1, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩))))) (.fork 3 8 (.leaf (.pay ⟨[0, 1, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((6,8),[0, 1, 2, 3, 8, 6, 4, 5]),((7,8),[0, 1, 2, 3, 8, 7, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)) (.fork 6 8 (.leaf (.pay ⟨[0, 1, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((7,8),[0, 1, 2, 6, 8, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)) (.leaf (.pay ⟨[0, 1, 3, 6],[7],[0, 1, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5])]⟩)))))))))))) else
  if j.val=6 then some (.free (.fork 0 8 (.leaf (.pay ⟨[0, 1, 3, 6, 7],[],[1, 0, 7, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((3,8),[0, 8, 3, 2, 6, 4, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[0, 1, 3, 6, 7],[],[1, 0, 7, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[0, 1, 6, 7, 8],[],[1, 0, 7, 4, 6, 2, 8],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 8,none,some 6,some 4,some 5]),((7,8),[some 0,some 1,some 2,some 8,none,some 7,some 4,some 5])],[((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 4, 5]),((7,8),[0, 1, 2, 8, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5]),((5,8),[0, 7, 4, 3, 2, 8, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 3, 5, 7],[6],[1, 0, 7, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,5),[some 0,some 7,some 4,some 3,some 2,some 1,none,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 7,some 4,some 3,some 2,none,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((7,6),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 7, 4, 3, 2, 1, 5])]⟩)))))) else
  none

private theorem checked5 : ∀ j : Fin 14, eligible (profile 5) (profile j) →
    Checks (profile 5) (profile j) (row5 j) := by decide +kernel

theorem choose5 (j : Fin 14) (h : eligible (profile 5) (profile j)) :
    Certificate (profile 5) (profile j) := certificate (checked5 j h)

private def row6 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.free (.fork 1 8 (.leaf (.pay ⟨[3, 4, 5, 6, 7],[],[3, 2, 7, 0, 6, 4, 5],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 6,some 4,some 3,some 2,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((4,8),[0, 6, 2, 1, 8, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩)) (.leaf (.pay ⟨[1, 3, 4, 5, 6],[7],[1, 0, 6, 2, 3, 4, 5],[((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,4),[some 0,some 6,some 2,some 1,none,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 6,none,some 4,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 6,some 4,some 3,some 2,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 7, 6, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)))) else
  if j.val=3 then some (.free (.fork 1 8 (.leaf (.pay ⟨[2, 3, 6, 7],[8],[3, 2, 6, 0, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 4,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((4,8),[0, 6, 2, 1, 8, 4, 5]),((7,8),[0, 6, 2, 1, 8, 7, 4, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 3, 5, 6],[7],[1, 0, 6, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 6,some 2,some 1,none,some 7,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)))) else
  if j.val=5 then some (.free (.fork 0 8 (.leaf (.pay ⟨[0, 1, 3, 6, 7],[],[1, 0, 6, 2, 3, 4, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((3,8),[0, 8, 3, 2, 6, 4, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[0, 1, 3, 6, 7],[],[1, 0, 6, 2, 3, 4, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[0, 1, 6, 7, 8],[],[1, 0, 6, 4, 7, 2, 8],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 8,none,some 6,some 4,some 5]),((7,8),[some 0,some 1,some 2,some 8,none,some 7,some 4,some 5])],[((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 4, 5]),((7,8),[0, 1, 2, 8, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 8, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 3, 5, 6],[7],[1, 0, 6, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)))))) else
  if j.val=6 then some (.free (.fork 0 8 (.leaf (.pay ⟨[1, 2, 3, 5, 6],[7],[1, 0, 6, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((3,8),[0, 8, 3, 2, 6, 4, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[2, 3, 5, 6, 7],[],[3, 2, 6, 0, 7, 4, 5],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 4, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 1, 8, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[0, 1, 3, 6, 8],[],[1, 0, 6, 4, 3, 2, 8],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 2,some 6,some 4,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,8),[some 0,some 1,none,some 8,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,8),[some 0,some 1,some 2,some 8,none,some 3,some 4,some 5]),((6,8),[some 0,some 1,some 2,some 8,none,some 6,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((3,8),[0, 1, 2, 8, 3, 4, 5]),((6,8),[0, 1, 2, 8, 6, 4, 5]),((7,8),[0, 1, 2, 8, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5]),((5,8),[0, 6, 4, 3, 2, 8, 5])]⟩)) (.fork 3 8 (.leaf (.pay ⟨[1, 2, 5, 6, 7],[],[1, 0, 6, 2, 7, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((6,8),[0, 1, 2, 3, 8, 6, 4, 5]),((7,8),[0, 1, 2, 3, 8, 7, 4, 5]),((3,5),[0, 1, 2, 6, 4, 3, 5]),((5,8),[0, 1, 2, 6, 4, 3, 8, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 3, 5, 6],[7],[1, 0, 6, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4,some 5]),((1,5),[some 0,some 6,some 4,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,5),[some 0,some 6,some 4,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 4,some 5]),((3,5),[some 0,some 1,some 2,some 6,some 4,some 3,none,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 4,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 4,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 4,some 5])],[((3,5),[0, 1, 2, 6, 4, 3, 5]),((6,7),[0, 1, 2, 6, 7, 4, 5]),((1,3),[0, 1, 3, 2, 6, 4, 5]),((1,5),[0, 6, 4, 3, 2, 1, 5])]⟩))))))) else
  if j.val=10 then some (.free (.leaf (.direct [0, 6, 4, 3, 2, 7, 5]))) else
  none

private theorem checked6 : ∀ j : Fin 14, eligible (profile 6) (profile j) →
    Checks (profile 6) (profile j) (row6 j) := by decide +kernel

theorem choose6 (j : Fin 14) (h : eligible (profile 6) (profile j)) :
    Certificate (profile 6) (profile j) := certificate (checked6 j h)

private def row7 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked7 : ∀ j : Fin 14, eligible (profile 7) (profile j) →
    Checks (profile 7) (profile j) (row7 j) := by decide +kernel

theorem choose7 (j : Fin 14) (h : eligible (profile 7) (profile j)) :
    Certificate (profile 7) (profile j) := certificate (checked7 j h)

end Erdos556External.C16Q5Certificates

namespace Erdos556External.C16Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C16WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row8 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked8 : ∀ j : Fin 14, eligible (profile 8) (profile j) →
    Checks (profile 8) (profile j) (row8 j) := by decide +kernel

theorem choose8 (j : Fin 14) (h : eligible (profile 8) (profile j)) :
    Certificate (profile 8) (profile j) := certificate (checked8 j h)

private def row9 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked9 : ∀ j : Fin 14, eligible (profile 9) (profile j) →
    Checks (profile 9) (profile j) (row9 j) := by decide +kernel

theorem choose9 (j : Fin 14) (h : eligible (profile 9) (profile j)) :
    Certificate (profile 9) (profile j) := certificate (checked9 j h)

private def row10 (j : Fin 14) : Option (Entry 5) :=
  if j.val=0 then some (.free (.fork 0 3 (.leaf (.pay ⟨[1, 2, 3, 4, 6, 7],[],[1, 0, 3, 4, 5, 6, 2, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 3,some 4,none,some 2,some 6,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[3, 4, 6, 7],[8],[3, 4, 5, 6, 0, 7],[((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 2,some 6,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((4,8),[some 0,some 6,some 2,some 1,some 8,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 5]),((6,8),[some 0,some 7,some 2,some 1,some 8,none,some 6,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 2,some 6,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 5]),((4,8),[0, 1, 8, 4, 3, 2, 6, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 3, 4, 6, 7],[],[1, 0, 6, 5, 4, 3, 2, 7],[((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 7,none,some 6,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩))))) else
  if j.val=6 then some (.free (.leaf (.direct [0, 7, 4, 3, 2, 6, 5]))) else
  if j.val=10 then some (.free (.fork 0 3 (.leaf (.pay ⟨[1, 2, 3, 4, 6, 7],[],[1, 0, 3, 4, 5, 6, 2, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 3,some 4,none,some 2,some 6,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 0 8 (.leaf (.pay ⟨[1, 3, 4, 6, 7],[],[1, 0, 6, 2, 3, 4, 5, 7],[((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((4,8),[0, 8, 4, 3, 2, 6, 5]),((6,8),[0, 8, 6, 2, 3, 4, 5]),((7,8),[0, 8, 7, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[1, 3, 4, 6, 7],[],[1, 0, 6, 2, 3, 4, 5, 7],[((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((3,8),[0, 1, 8, 3, 2, 6, 5]),((4,8),[0, 1, 8, 4, 3, 2, 6, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.fork 2 4 (.leaf (.pay ⟨[0, 1, 3, 4, 6],[7],[1, 0, 6, 2, 3, 4],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,3),[some 0,none,some 3,some 4,some 2,some 6,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 1,none,some 3,some 2,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])],[((1,3),[0, 1, 3, 4, 2, 6, 5]),((1,4),[0, 1, 4, 3, 2, 6, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 3, 4, 6, 7],[],[1, 0, 6, 2, 3, 4, 5, 7],[((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 2,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((1,3),[0, 6, 2, 1, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5])]⟩))))))) else
  none

private theorem checked10 : ∀ j : Fin 14, eligible (profile 10) (profile j) →
    Checks (profile 10) (profile j) (row10 j) := by decide +kernel

theorem choose10 (j : Fin 14) (h : eligible (profile 10) (profile j)) :
    Certificate (profile 10) (profile j) := certificate (checked10 j h)

private def row11 (_ : Fin 14) : Option (Entry 5) :=
  none

private theorem checked11 : ∀ j : Fin 14, eligible (profile 11) (profile j) →
    Checks (profile 11) (profile j) (row11 j) := by decide +kernel

theorem choose11 (j : Fin 14) (h : eligible (profile 11) (profile j)) :
    Certificate (profile 11) (profile j) := certificate (checked11 j h)

end Erdos556External.C16Q5Certificates

namespace Erdos556External.C16Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C16WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def row12 (j : Fin 14) : Option (Entry 5) :=
  if j.val=1 then some (.free (.fork 1 3 (.leaf (.pay ⟨[1, 2, 4, 5, 6, 7],[],[1, 2, 3, 4, 5, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,5),[some 0,some 6,some 3,some 1,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[1, 4, 5, 6, 7],[],[1, 0, 6, 5, 4, 3, 7],[((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((4,8),[0, 1, 8, 4, 3, 6, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((5,8),[0, 6, 3, 2, 1, 8, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[1, 2, 3, 4, 5, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩))))) else
  if j.val=12 then some (.free (.fork 0 2 (.leaf (.pay ⟨[1, 2, 3, 4, 6, 7],[],[1, 2, 0, 6, 3, 4, 5, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,3),[some 0,some 2,some 1,none,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,7),[some 0,some 1,some 2,some 3,none,some 7,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((1,4),[0, 2, 1, 4, 3, 6, 5])]⟩)) (.fork 1 3 (.leaf (.pay ⟨[1, 2, 4, 5, 6, 7],[],[1, 2, 3, 4, 5, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,5),[some 0,some 6,some 3,some 2,some 1,none,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,5),[some 0,some 6,some 3,some 1,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[2, 3, 4, 6, 8],[],[4, 5, 6, 3, 2, 1, 8],[((2,3),[some 0,some 1,some 2,none,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,8),[some 0,some 1,some 8,none,some 2,some 3,some 4,some 5]),((3,4),[some 0,some 1,some 2,some 3,none,some 4,some 5]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 5]),((3,8),[some 0,some 1,some 8,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,8),[some 0,some 1,some 8,none,some 4,some 3,some 6,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 3,some 4,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((4,8),[0, 1, 8, 4, 3, 6, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5]),((5,8),[0, 6, 3, 2, 1, 8, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)) (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[1, 2, 3, 4, 5, 6, 0, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((1,4),[0, 6, 3, 2, 1, 4, 5])]⟩)))))) else
  none

private theorem checked12 : ∀ j : Fin 14, eligible (profile 12) (profile j) →
    Checks (profile 12) (profile j) (row12 j) := by decide +kernel

theorem choose12 (j : Fin 14) (h : eligible (profile 12) (profile j)) :
    Certificate (profile 12) (profile j) := certificate (checked12 j h)

private def row13 (j : Fin 14) : Option (Entry 5) :=
  if j.val=2 then some (.free (.fork 0 8 (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[2, 1, 6, 5, 4, 3, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((4,8),[0, 8, 4, 3, 2, 1, 6, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[2, 4, 5, 6, 7],[],[2, 1, 6, 5, 4, 3, 7],[((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,5),[some 0,some 1,some 6,some 3,some 2,none,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,5),[some 0,some 1,some 2,some 3,some 4,none,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((5,6),[some 0,some 1,some 2,some 3,some 6,none,some 5]),((5,7),[some 0,some 1,some 2,some 3,some 7,none,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((4,8),[0, 1, 8, 4, 3, 6, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5])]⟩)) (.leaf (.pay ⟨[0, 1, 2, 4, 6],[7],[0, 1, 2, 3, 4, 5, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 7,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 7,none,some 6,some 5])],[((6,7),[0, 1, 2, 3, 7, 6, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5])]⟩))))) else
  if j.val=13 then some (.free (.fork 0 8 (.leaf (.pay ⟨[1, 2, 4, 6, 7],[],[2, 1, 6, 3, 4, 5, 7],[((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5]),((1,8),[0, 8, 1, 2, 3, 4, 5]),((2,8),[0, 8, 2, 1, 6, 3, 4, 5]),((4,8),[0, 8, 4, 3, 2, 1, 6, 5]),((6,8),[0, 8, 6, 1, 2, 3, 4, 5]),((7,8),[0, 8, 7, 1, 2, 3, 4, 5])]⟩)) (.fork 1 8 (.leaf (.pay ⟨[0, 1, 2, 4, 6],[7],[0, 1, 2, 3, 4, 5, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((4,8),[0, 1, 8, 4, 3, 6, 5]),((6,8),[0, 1, 8, 6, 3, 4, 5]),((7,8),[0, 1, 8, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5])]⟩)) (.fork 2 8 (.leaf (.pay ⟨[0, 1, 4, 6, 7],[],[0, 1, 6, 3, 4, 5, 7],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((4,8),[0, 1, 2, 8, 4, 3, 6, 5]),((6,8),[0, 1, 2, 8, 6, 3, 4, 5]),((7,8),[0, 1, 2, 8, 7, 3, 4, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5])]⟩)) (.leaf (.pay ⟨[0, 1, 2, 4, 6],[7],[0, 1, 2, 3, 4, 5, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4,some 5]),((0,2),[some 0,none,some 2,some 1,some 6,some 3,some 4,some 5]),((0,4),[some 0,none,some 4,some 3,some 2,some 1,some 6,some 5]),((0,6),[some 0,none,some 6,some 1,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5]),((1,2),[some 0,some 1,none,some 2,some 3,some 4,some 5]),((1,4),[some 0,some 1,none,some 4,some 3,some 6,some 5]),((1,6),[some 0,some 1,none,some 6,some 3,some 4,some 5]),((1,7),[some 0,some 1,none,some 7,some 3,some 4,some 5]),((2,4),[some 0,some 1,some 2,none,some 4,some 3,some 6,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4,some 5]),((2,7),[some 0,some 1,some 2,none,some 7,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((6,7),[some 0,some 1,some 2,some 3,some 6,none,some 7,some 5])],[((6,7),[0, 1, 2, 3, 6, 7, 5]),((2,4),[0, 1, 2, 4, 3, 6, 5]),((0,2),[0, 2, 1, 6, 3, 4, 5]),((0,4),[0, 4, 3, 2, 1, 6, 5])]⟩)))))) else
  none

private theorem checked13 : ∀ j : Fin 14, eligible (profile 13) (profile j) →
    Checks (profile 13) (profile j) (row13 j) := by decide +kernel

theorem choose13 (j : Fin 14) (h : eligible (profile 13) (profile j)) :
    Certificate (profile 13) (profile j) := certificate (checked13 j h)

end Erdos556External.C16Q5Certificates

namespace Erdos556External.C16Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C16WeakDetourData
open C32Q5Certificates (profile profile_cover)
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem table (i j : Fin 14) (h : eligible (profile i) (profile j)) :
    Certificate (profile i) (profile j) := by
  fin_cases i
  · exact choose0 j h
  · exact choose1 j h
  · exact choose2 j h
  · exact choose3 j h
  · exact choose4 j h
  · exact choose5 j h
  · exact choose6 j h
  · exact choose7 j h
  · exact choose8 j h
  · exact choose9 j h
  · exact choose10 j h
  · exact choose11 j h
  · exact choose12 j h
  · exact choose13 j h

theorem choose (B C : Finset (Core 5)) (left : ValidProfile B) (right : ValidProfile C)
    (room : eligible B C) : Certificate B C := by
  obtain ⟨i,rfl⟩ := profile_cover B left
  obtain ⟨j,rfl⟩ := profile_cover C right
  exact table i j room

#print axioms choose
end Erdos556External.C16Q5Certificates
