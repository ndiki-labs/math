module
import all OddFanGrid
namespace Erdos556External.OddFanThetaTrace
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 1700000

def arc (m i j : Nat) : Bool := m.testBit (44*i+j)
def pair (i j : Nat) : Nat := (1 <<< (44*i+j)) ||| (1 <<< (44*j+i))
def digit (code i : Nat) := (code >>> (6*i)) &&& 63

def trace (m cap code k taken : Nat) : Bool :=
  let v := digit code k
  decide (v<cap) && !taken.testBit v &&
  match k with
  | 0 => true
  | k+1 => arc m (digit code k) (digit code (k+1)) &&
      trace m cap code k (taken ||| (1 <<< (digit code (k+1))))

def valid (p q rim m cap code : Nat) : Bool :=
  let c := code/64
  if code%64=30 then
    trace m cap c rim 0 && arc m (digit c rim) (digit c 0)
  else if 31≤code%64 then
    let d := code%64-27
    decide (4≤d ∧ d<q) && (digit c 0==p+1) && (digit c d==p+q+1) && trace m cap c d 0 &&
      decide (∀ t : Fin (d+1),p<digit c t.val ∧ digit c t.val≠p+q+2)
  else
    let d := p+1+code%64
    decide (d≤rim) && (digit c 0==0) && (digit c d==p) && trace m cap c d 0 &&
      decide (∀ t : Fin (d+1),digit c t.val≠p+q+2)

theorem trace_sound {m cap code k taken : Nat} (cert : trace m cap code k taken=true) :
    (∀ i≤k,digit code i<cap ∧ taken.testBit (digit code i)=false) ∧
    (∀ i j,i<j→j≤k→digit code i≠digit code j) ∧
    (∀ i<k,arc m (digit code i) (digit code (i+1))=true) := by
  induction k generalizing taken with
  | zero =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cert
    refine ⟨?_,fun _ _ lt le=>by omega,fun _ lt=>by omega⟩
    intro i hi
    rw [show i=0 by omega]
    exact cert.1
  | succ k ih =>
    simp only [trace,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at cert
    obtain ⟨latest,step,prior⟩ := cert
    obtain ⟨seen,diff,edges⟩ := ih prior
    have prev (i : Nat) (hi : i≤k) : taken.testBit (digit code i)=false ∧
        digit code i≠digit code (k+1) := by
      have free := (seen i hi).2
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at free
      refine ⟨free.1,?_⟩
      intro eq
      have wrong := free.2
      rw [eq] at wrong
      simp [Nat.testBit_shiftLeft] at wrong
    refine ⟨?_,?_,?_⟩
    · intro i hi
      by_cases endp : i=k+1
      · rw [endp]
        exact latest
      exact ⟨(seen i (by omega)).1,(prev i (by omega)).1⟩
    · intro i j h le
      by_cases last : j=k+1
      · rw [last]
        exact (prev _ (by omega)).2
      exact diff _ _ h (by omega)
    intro i lt
    by_cases last : i=k
    · rw [last]
      exact step
    exact edges _ (by omega)

def Sound {V : Type} (G : SimpleGraph V) (v : Nat→V) (cap m : Nat) : Prop :=
  ∀ i j,i<cap→j<cap→arc m i j=true→G.Adj (v i) (v j)

theorem add {V : Type} {G : SimpleGraph V} {v : Nat→V} {cap m a b : Nat}
    (sound : Sound G v cap m) (hi : b<44) (lo : a<44) (size : cap≤44)
    (hit : G.Adj (v a) (v b)) : Sound G v cap (m ||| pair a b) := by
  intro i j short small edge
  unfold arc pair at edge
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_or,Bool.or_eq_true_iff] at edge
  rcases edge with edge|edge|edge
  · exact sound _ _ short small edge
  · have eq : 44*i+j=44*a+b := by
      simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
      omega
    rwa [show i=a by omega,show j=b by omega]
  have eq : 44*i+j=44*b+a := by
    simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
    omega
  rw [show i=b by omega,show j=a by omega]
  exact hit.symm

private theorem traced {V : Type} {G : SimpleGraph V} {v : Nat→V} {d cap m c : Nat}
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j) (sound : Sound G v cap m)
    (good : trace m cap c d 0=true) :
    ∃ R : Path G.Adj (d+1),∀ i,R.vertex i=v (digit c i.val) := by
  obtain ⟨low,diff,edges⟩:=trace_sound good
  let tag (i : Fin (d+1)):=digit c i.val
  have small (i : Fin (d+1)) : tag i<cap := (low i.val (by omega)).1
  have unique : Function.Injective (fun i=>v (tag i)) := by
    intro i j eq
    have same:=inj _ _ (small i) (small j) eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (diff _ _ h (by omega) same).elim
    · exact h
    exact (diff _ _ h (by omega) same.symm).elim
  exact ⟨⟨fun i=>v (tag i),unique,fun i=>sound _ _ (small i.castSucc) (small i.succ)
    (edges i.val i.isLt)⟩,fun _=>rfl⟩

def Blocked {V : Type} [Fintype V] (G : SimpleGraph V) (p q rim : Nat) (v : Nat→V) :=
  (¬(labelled G).HasCycleLength (rim+1)) ∧
  (∀ d,p<d→d≤rim→∀ R : Path G.Adj (d+1),
    R.vertex 0=v 0 → R.vertex (Fin.last d)=v p → (∀ i,R.vertex i≠v (p+q+2)) → False) ∧
  (∀ d,4≤d→d<q→∀ R : Path G.Adj (d+1),
    R.vertex 0=v (p+1) → R.vertex (Fin.last d)=v (p+q+1) →
    (∀ i,R.vertex i≠v (p+q+2)) → (∀ i : Fin (p+1),∀ j,v i.val≠R.vertex j) → False)

theorem contradiction {V : Type} [Fintype V] {G : SimpleGraph V} {v : Nat→V} {p q rim cap m code : Nat}
    (blocked : Blocked G p q rim v) (size : p+q+3≤cap)
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j)
    (sound : Sound G v cap m) (legal : valid p q rim m cap code=true) : False := by
  let c := code/64
  unfold valid at legal
  dsimp only at legal
  split at legal
  · simp only [Bool.and_eq_true] at legal
    obtain ⟨checked,closing⟩ := legal
    obtain ⟨low,diff,edges⟩ := trace_sound checked
    let y (i : Fin (rim+1)) := v (digit c i.val)
    have small (i : Fin (rim+1)) : digit c i.val<cap := (low i.val (by omega)).1
    have once : Function.Injective y := by
      intro i j equal
      have same := inj _ _ (small i) (small j) equal
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (diff _ _ h (by omega) same).elim
      · exact h
      exact (diff _ _ h (by omega) same.symm).elim
    have step (i : Fin rim) : G.Adj (y i.castSucc) (y i.succ) :=
      sound _ _ (small i.castSucc) (small i.succ) (edges i.val i.isLt)
    have finish : G.Adj (y (Fin.last rim)) (y 0) := sound _ _ (small (Fin.last rim)) (small 0) closing
    let e := Fintype.equivFin V
    apply blocked.1
    refine ⟨fun i=>e (y i),e.injective.comp once,?_⟩
    intro i
    have trueStep (a b : Fin (rim+1)) (adjacent : G.Adj (y a) (y b)) : (labelled G).Adj (e (y a)) (e (y b)) := by
      change G.Adj (e.symm (e (y a))) (e.symm (e (y b)))
      rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    by_cases before : i.val<rim
    · let j : Fin rim := ⟨i.val,before⟩
      have same : i=j.castSucc := Fin.ext rfl
      have next : RamseyC9.cycleStep i 1=j.succ := Fin.ext (by
        change (i.val+1)%(rim+1)=i.val+1
        exact Nat.mod_eq_of_lt (by omega))
      exact trueStep i _ (by rw [next,same];exact step j)
    have last : i=Fin.last rim := Fin.ext (by simp;omega)
    have next : RamseyC9.cycleStep i 1=0 := Fin.ext (by
      change (i.val+1)%(rim+1)=0
      rw [last,Fin.val_last,Nat.mod_self])
    exact trueStep i _ (by rw [next,last];exact finish)
  split at legal
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
    obtain ⟨⟨⟨⟨⟨lo,hi⟩,l⟩,r⟩,checked⟩,safe⟩ := legal
    obtain ⟨R,eq⟩:=traced inj sound checked
    have small := (trace_sound checked).1
    apply blocked.2.2 _ lo hi R
    · exact (eq 0).trans (congrArg v l)
    · exact (eq (Fin.last _)).trans (congrArg v r)
    · intro i h
      exact (safe i).2 (inj _ _ (small i.val (by omega)).1 (by omega) ((eq i).symm.trans h))
    intro i j h
    have bad := inj _ _ (show i.val<cap by omega) (small j.val (by omega)).1 (h.trans (eq j))
    have large := (safe j).1
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
  obtain ⟨⟨⟨⟨bound,l⟩,r⟩,checked⟩,safe⟩ := legal
  obtain ⟨R,eq⟩:=traced inj sound checked
  have small := (trace_sound checked).1
  apply blocked.2.1 _ (by omega) bound R
  · exact (eq 0).trans (congrArg v l)
  · exact (eq (Fin.last _)).trans (congrArg v r)
  intro i h
  exact safe i (inj _ _ (small i.val (by omega)).1 (by omega) ((eq i).symm.trans h))

#print axioms contradiction
end Erdos556External.OddFanThetaTrace
namespace Erdos556External.OddFanThetaCount
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open OddFanThetaTrace
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {n : Nat}
def Deny {V : Type} (G : SimpleGraph V) (v : Nat→V) (n m : Nat) : Prop :=
  Sound G v n m → False
def Far (n : Nat) {V : Type} (v : Nat→V) (x : V) : Prop := ∀ i : Fin n,v i.val≠x

private theorem count {V : Type} [Fintype V] (v : Nat→V)
    (inj : ∀ i j,i<n→j<n→v i=v j→i=j) :
    Fintype.card {x : V // Far n v x}+n≤Fintype.card V := by
  classical
  let Z := {x : V // Far n v x}
  let send : Z ⊕ Fin n → V := Sum.elim Subtype.val (fun i=>v i.val)
  have once : Function.Injective send := by
    intro a b eq
    rcases a with x|i <;> rcases b with y|j
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (x.property j eq.symm).elim
    · exact (y.property i eq).elim
    exact congrArg Sum.inr (Fin.ext (inj _ _ i.isLt j.isLt eq))
  have bound := Fintype.card_le_of_injective send once
  rwa [Fintype.card_sum,Fintype.card_fin] at bound


theorem total {V : Type} [Fintype V] {k δ cap : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (v : Nat→V)
    (inj : ∀ i j,i<n→j<n→v i=v j→i=j)
    (r : Fin k→Fin n) (cost : cap+Fintype.card V<k*δ+n)
    (label : Fin k→Fin n→Nat)
    (range : ∀ (i : Fin k) (j : Fin n),G.Adj (v (r i).val) (v j.val)→label i j < cap)
    (unique : ∀ (i : Fin k) (j : Fin n) (a : Fin k) (b : Fin n),G.Adj (v (r i).val) (v j.val)→G.Adj (v (r a).val) (v b.val)→
      label i j=label a b→i=a ∧ j=b)
    (outside : ∀ i j,i<j → ∀ x,Far n v x→G.Adj (v (r i).val) x→¬G.Adj (v (r j).val) x) : False := by
  classical
  let Z := {x : V // Far n v x}
  let D := Σ i : Fin k,{x : V // G.Adj (v (r i).val) x}
  have select (d : D) : ∃ z : Fin cap ⊕ Z,
      (∃ j : Fin n,∃ a : Fin cap,z=Sum.inl a ∧ v j.val=d.2.val ∧ a.val=label d.1 j) ∨
      (∃ x : Z,z=Sum.inr x ∧ x.val=d.2.val) := by
    by_cases far : Far n v d.2.val
    · exact ⟨Sum.inr ⟨d.2.val,far⟩,Or.inr ⟨_,rfl,rfl⟩⟩
    unfold Far at far
    push Not at far
    obtain ⟨j,eq⟩ := far
    have valid := d.2.property
    rw [←eq] at valid
    let a : Fin cap := ⟨label d.1 j,range _ _ valid⟩
    exact ⟨Sum.inl a,Or.inl ⟨j,a,rfl,eq,rfl⟩⟩
  choose send good using select
  have once : Function.Injective send := by
    rintro ⟨i,x,hx⟩ ⟨a,y,hy⟩ eq
    obtain (⟨j,t,e,h,lab⟩|⟨z,e,h⟩) := good ⟨i,x,hx⟩ <;>
      obtain (⟨b,u,f,l,val⟩|⟨w,f,l⟩) := good ⟨a,y,hy⟩ <;> rw [e,f] at eq
    · change v j.val=x at h
      change v b.val=y at l
      subst x y
      have same : t=u := Sum.inl.inj eq
      have labels : label i j=label a b := lab.symm.trans ((congrArg Fin.val same).trans val)
      obtain ⟨rfl,rfl⟩ := unique i j a b hx hy labels
      rfl
    · cases eq
    · cases eq
    have same : z=w := Sum.inr.inj eq
    subst w
    change z.val=x at h
    change z.val=y at l
    subst x y
    have ij : i=a := by
      rcases lt_trichotomy i a with lt|e|gt
      · exact (outside i a lt z.val z.property hx hy).elim
      · exact e
      exact (outside a i gt z.val z.property hy hx).elim
    subst a
    rfl
  have bound := Fintype.card_le_of_injective send once
  rw [Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin] at bound
  change (∑ i : Fin k,degree G.Adj (v (r i).val))≤cap+Fintype.card Z at bound
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>minimum (v (r i).val))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
  have order := count v inj
  change Fintype.card Z+n≤Fintype.card V at order
  omega

#print axioms total
end Erdos556External.OddFanThetaCount

namespace Erdos556External.OddFanThetaProof
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open OddFanThetaTrace OddFanThetaCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Rows (p q k : Nat) := Fin k→Fin (p+q+3)

def put (m i j : Nat) : Nat := m ||| pair i j

def External {p q rim k : Nat} (m : Nat) (r : Rows p q k) (data : Fin k→Fin k→Nat) : Prop :=
  (∀ a : Fin (p+q+4),arc m a.val (p+q+3)=false ∧ arc m (p+q+3) a.val=false) ∧
  ∀ i j : Fin k,i<j→valid p q rim (put (put m (r i).val (p+q+3)) (r j).val (p+q+3)) (p+q+4) (data i j)=true

instance {p q rim k : Nat} (m : Nat) (r : Rows p q k) (data : Fin k→Fin k→Nat) :
    Decidable (External (p:=p) (q:=q) (rim:=rim) m r data) := by unfold External;infer_instance

def Internal {p q rim k : Nat} (m cap : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin (p+q+3),
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin (p+q+3),code h l=c →
        (i=h ∧ j=l) ∨ valid p q rim (put M (r h).val l.val) (p+q+3) (block i j h l)=true
    else a=j ∨ valid p q rim M (p+q+3) (c-cap)=true

instance {p q rim k : Nat} (m cap : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Decidable (Internal (p:=p) (q:=q) (rim:=rim) m cap r code block) := by
  unfold Internal
  infer_instance

structure Board {V : Type} [Fintype V] (G : SimpleGraph V) (v : Nat→V) (p q δ rim credit floor : Nat) : Prop where
  roof : p+q≤40
  minimum : ∀ x,δ≤degree G.Adj x
  inj : ∀ i j,i<(p+q+3)→j<(p+q+3)→v i=v j→i=j
  impossible : ∀ {w : Nat→V} {cap m code : Nat},
    p+q+3≤cap → (∀ i,i<p+q+3 → w i=v i) →
    (∀ i j,i<cap→j<cap→w i=w j→i=j) → Sound G w cap m → valid p q rim m cap code=true → False
  margin : Fintype.card V+credit≤4*δ
  stock : floor≤δ

theorem score {V : Type} [Fintype V] {p q δ rim credit floor k m cap : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v p q δ rim credit floor)
    (cost : cap+Fintype.card V<k*δ+(p+q+3))
    (r : Rows p q k) (outer : Fin k→Fin k→Nat) (cert : External (p:=p) (q:=q) (rim:=rim) m r outer)
    (code : Fin k→Fin (p+q+3)→Nat) (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat)
    (table : Internal (p:=p) (q:=q) (rim:=rim) m cap r code block) : Deny G v (p+q+3) m := by
  intro sound
  have roof := board.roof
  have hit (i : Fin k) (j : Fin (p+q+3)) (e : G.Adj (v (r i).val) (v j.val)) :
      Sound G v (p+q+3) (put m (r i).val j.val) :=
    add sound (by have:=j.isLt;omega) (by have:=(r i).isLt;omega) (by omega) e
  have range (i : Fin k) (j : Fin (p+q+3)) (e : G.Adj (v (r i).val) (v j.val)) : code i j < cap := by
    by_contra high
    have t := table i j
    dsimp only at t
    rw [ite_eq_right high] at t
    rcases t with same|kill
    · rw [same] at e
      exact G.irrefl e
    exact board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (hit _ _ e) kill
  apply total (n:=p+q+3) G board.minimum v board.inj r cost code range
  · intro i j a b x y eq
    have t := table i j
    dsimp only at t
    rw [ite_eq_left (range i j x)] at t
    rcases t a b eq.symm with same|kill
    · exact same
    exact (board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (add (hit _ _ x) (by have:=b.isLt;omega)
      (by have:=(r a).isLt;omega) (by omega) y) kill).elim
  intro i j lt x far left right
  let w (u : Nat) := if u<(p+q+3) then v u else x
  have inj : ∀ a b,a<(p+q+4)→b<(p+q+4)→w a=w b→a=b := by
    intro a b ha hb eq
    unfold w at eq
    split_ifs at eq with sa sb sb
    · exact board.inj _ _ sa sb eq
    · exact (far ⟨a,sa⟩ eq).elim
    · exact (far ⟨b,sb⟩ eq.symm).elim
    omega
  have lift : Sound G w (p+q+4) m := by
    intro a b ha hb edge
    have safe : a<(p+q+3) ∧ b<(p+q+3) := by
      constructor
      · by_contra no
        rw [show a=(p+q+3) by omega] at edge
        exact Bool.noConfusion ((cert.1 ⟨b,hb⟩).2.symm.trans edge)
      by_contra no
      rw [show b=(p+q+3) by omega] at edge
      exact Bool.noConfusion ((cert.1 ⟨a,ha⟩).1.symm.trans edge)
    unfold w
    rw [ite_eq_left safe.1,ite_eq_left safe.2]
    exact sound _ _ safe.1 safe.2 edge
  have known (a : Fin k) (e : G.Adj (v (r a).val) x) : G.Adj (w (r a).val) (w (p+q+3)) := by
    unfold w
    rw [ite_eq_left (r a).isLt,ite_eq_right (lt_irrefl _)]
    exact e
  exact board.impossible (w:=w) (by omega) (fun i h=>by unfold w;rw [ite_eq_left h]) inj
    (add (add lift (by omega) (by have:=(r i).isLt;omega) (by omega) (known i left))
      (by omega) (by have:=(r j).isLt;omega) (by omega) (known j right)) (cert.2 i j lt)

#print axioms score
end Erdos556External.OddFanThetaProof




namespace Erdos556External.OddFanThetaProof
open SimpleGraph OddFanThetaTrace OddFanThetaCount
set_option autoImplicit false
set_option maxHeartbeats 2000000
def InternalSet {p q rim k : Nat} (m cap ban : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin (p+q+3),
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin (p+q+3),code h l=c →
        (i=h ∧ j=l) ∨ valid p q rim (put M (r h).val l.val) (p+q+3) (block i j h l)=true
    else a=j ∨ arc ban a.val j.val=true ∨ valid p q rim M (p+q+3) (c-cap)=true

instance {p q rim k : Nat} (m cap ban : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Decidable (InternalSet (p:=p) (q:=q) (rim:=rim) m cap ban r code block) := by
  unfold InternalSet
  infer_instance

theorem scoreSet {V : Type} [Fintype V] {p q δ rim credit floor k m cap ban : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v p q δ rim credit floor)
    (cost : cap+Fintype.card V<k*δ+(p+q+3))
    (r : Rows p q k) (outer : Fin k→Fin k→Nat) (cert : External (p:=p) (q:=q) (rim:=rim) m r outer)
    (code : Fin k→Fin (p+q+3)→Nat) (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat)
    (table : InternalSet (p:=p) (q:=q) (rim:=rim) m cap ban r code block)
    (deny : ∀ a b : Fin (p+q+3),arc ban a.val b.val=true→Deny G v (p+q+3) (put m a.val b.val)) : Deny G v (p+q+3) m := by
  intro sound
  have roof := board.roof
  have hit (i : Fin k) (j : Fin (p+q+3)) (e : G.Adj (v (r i).val) (v j.val)) :
      Sound G v (p+q+3) (put m (r i).val j.val) :=
    add sound (by have:=j.isLt;omega) (by have:=(r i).isLt;omega) (by omega) e
  have range (i : Fin k) (j : Fin (p+q+3)) (e : G.Adj (v (r i).val) (v j.val)) : code i j < cap := by
    by_contra high
    have t := table i j
    dsimp only at t
    rw [ite_eq_right high] at t
    rcases t with same|banHit|kill
    · rw [same] at e
      exact G.irrefl e
    · exact deny (r i) j banHit (hit _ _ e)
    exact board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (hit _ _ e) kill
  apply total (n:=p+q+3) G board.minimum v board.inj r cost code range
  · intro i j a b x y eq
    have t := table i j
    dsimp only at t
    rw [ite_eq_left (range i j x)] at t
    rcases t a b eq.symm with same|kill
    · exact same
    exact (board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (add (hit _ _ x) (by have:=b.isLt;omega)
      (by have:=(r a).isLt;omega) (by omega) y) kill).elim
  intro i j lt x far left right
  let w (u : Nat) := if u<(p+q+3) then v u else x
  have inj : ∀ a b,a<(p+q+4)→b<(p+q+4)→w a=w b→a=b := by
    intro a b ha hb eq
    unfold w at eq
    split_ifs at eq with sa sb sb
    · exact board.inj _ _ sa sb eq
    · exact (far ⟨a,sa⟩ eq).elim
    · exact (far ⟨b,sb⟩ eq.symm).elim
    omega
  have lift : Sound G w (p+q+4) m := by
    intro a b ha hb edge
    have safe : a<(p+q+3) ∧ b<(p+q+3) := by
      constructor
      · by_contra no
        rw [show a=(p+q+3) by omega] at edge
        exact Bool.noConfusion ((cert.1 ⟨b,hb⟩).2.symm.trans edge)
      by_contra no
      rw [show b=(p+q+3) by omega] at edge
      exact Bool.noConfusion ((cert.1 ⟨a,ha⟩).1.symm.trans edge)
    unfold w
    rw [ite_eq_left safe.1,ite_eq_left safe.2]
    exact sound _ _ safe.1 safe.2 edge
  have known (a : Fin k) (e : G.Adj (v (r a).val) x) : G.Adj (w (r a).val) (w (p+q+3)) := by
    unfold w
    rw [ite_eq_left (r a).isLt,ite_eq_right (lt_irrefl _)]
    exact e
  exact board.impossible (w:=w) (by omega) (fun i h=>by unfold w;rw [ite_eq_left h]) inj
    (add (add lift (by omega) (by have:=(r i).isLt;omega) (by omega) (known i left))
      (by omega) (by have:=(r j).isLt;omega) (by omega) (known j right)) (cert.2 i j lt)

#print axioms score

#print axioms scoreSet
end Erdos556External.OddFanThetaProof

namespace Erdos556External.OddFanThetaProof
open SimpleGraph OddFanThetaCount OddFanThetaTrace
set_option autoImplicit false
set_option maxHeartbeats 1300000

def Forward (p q i g a b : Nat) : Prop :=
  (a+1=b ∧ b<p+1) ∨ (a+1=b ∧ p+1≤a ∧ b≤p+q+1) ∨
  (a=i ∧ b=p+1) ∨ (a=i+g ∧ b=p+q+1) ∨ (a=0 ∧ b=p) ∨
  (a=0 ∧ b=p+q+2) ∨ (a=p ∧ b=p+q+2)
instance (p q i g a b : Nat) : Decidable (Forward p q i g a b) := by unfold Forward;infer_instance

def Cover (p q i g m : Nat) : Prop :=
  ∀ a b : Fin (p+q+3),arc m a.val b.val=true →
    Forward p q i g a.val b.val ∨ Forward p q i g b.val a.val
instance (p q i g m : Nat) : Decidable (Cover p q i g m) := by unfold Cover;infer_instance

def Paid (p q i g rim credit floor : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V},
  Board G v p q δ rim credit floor → (∀ a b,a<p+q+3→b<p+q+3→Forward p q i g a b→G.Adj (v a) (v b)) → False

theorem paid {p q i g rim credit floor m : Nat} (cover : Cover p q i g m)
    (proof : ∀ {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V},
      Board G v p q δ rim credit floor → Deny G v (p+q+3) m) : Paid p q i g rim credit floor := by
  intro V _ δ G v board first
  apply proof board
  intro a b sa sb edge
  rcases cover ⟨a,sa⟩ ⟨b,sb⟩ edge with hit|hit
  · exact first _ _ sa sb hit
  exact (first _ _ sb sa hit).symm

theorem cycle {p q i g rim credit floor m code : Nat} (cover : Cover p q i g m)
    (witness : valid p q rim m (p+q+3) code=true) : Paid p q i g rim credit floor := by
  refine paid cover ?_
  intro V _ δ G v board sound
  exact board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj sound witness

#print axioms paid
#print axioms cycle
end Erdos556External.OddFanThetaProof

namespace Erdos556External.OddFanThetaProof
open OddFanThetaTrace
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {p q rim k : Nat} (m cap ban : Nat) (r : Rows p q k)
    (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat)
    (size : Nat→Nat) (bucket : Nat→Nat→Fin k × Fin (p+q+3))

def Grouped (rim : Nat) :=
  ∀ i : Fin k,∀ j : Fin (p+q+3),
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      (∃ b : Fin (size c),bucket c b.val=(i,j)) ∧
      ∀ b : Fin (size c),
        let x := bucket c b.val
        (i=x.1 ∧ j=x.2) ∨ valid p q rim (put M (r x.1).val x.2.val) (p+q+3) (block i j x.1 x.2)=true
    else a=j ∨ arc ban a.val j.val=true ∨ valid p q rim M (p+q+3) (c-cap)=true

instance : Decidable (Grouped (p:=p) (q:=q) m cap ban r code block size bucket rim) := by
  unfold Grouped
  infer_instance

theorem grouped_sound (check : Grouped (p:=p) (q:=q) m cap ban r code block size bucket rim) :
    InternalSet (p:=p) (q:=q) (rim:=rim) m cap ban r code block := by
  intro i j
  have t := check i j
  dsimp only at t ⊢
  by_cases hc : code i j<cap
  · rw [ite_eq_left hc] at t ⊢
    intro h l eq
    have w := check h l
    dsimp only at w
    rw [eq,ite_eq_left hc] at w
    obtain ⟨b,hit⟩ := w.1
    have valid := t.2 b
    simpa only [hit] using valid
  rw [ite_eq_right hc] at t ⊢
  exact t

#print axioms grouped_sound
end Erdos556External.OddFanThetaProof
