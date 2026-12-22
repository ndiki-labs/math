module
import all Erdos556External.TriangleEvenCycle116
import all ShortExteriorSplice
namespace Erdos556External.C10EightTrace
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 1700000

def arc (m i j : Nat) : Bool := m.testBit (18*i+j)
def pair (i j : Nat) : Nat := (1 <<< (18*i+j)) ||| (1 <<< (18*j+i))
def digit (code i : Nat) := (code >>> (5*i)) &&& 31

def trace (m cap code k taken : Nat) : Bool :=
  let v := digit code k
  decide (v<cap) && !taken.testBit v &&
  match k with
  | 0 => true
  | k+1 => arc m (digit code k) (digit code (k+1)) &&
      trace m cap code k (taken ||| (1 <<< (digit code (k+1))))

def valid (p m cap code : Nat) : Bool :=
  let c := code/16
  if code%16=9 then
    trace m cap c 9 0 && arc m (digit c 9) (digit c 0)
  else if 10≤code%16 then
    let d := code%16-7
    decide (3≤d ∧ d≤7) && (digit c 0==p+1) && (digit c d==p+9) && trace m cap c d 0 &&
      decide (∀ t : Fin (d+1),p<digit c t.val)
  else
    let d := p+1+code%16
    decide (d≤9) && (digit c 0==0) && (digit c d==p) && trace m cap c d 0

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
    (sound : Sound G v cap m) (hi : b<18) (lo : a<18) (size : cap≤18)
    (hit : G.Adj (v a) (v b)) : Sound G v cap (m ||| pair a b) := by
  intro i j short small edge
  unfold arc pair at edge
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_or,Bool.or_eq_true_iff] at edge
  rcases edge with edge|edge|edge
  · exact sound _ _ short small edge
  · have eq : 18*i+j=18*a+b := by
      simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
      omega
    rwa [show i=a by omega,show j=b by omega]
  have eq : 18*i+j=18*b+a := by
    simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
    omega
  rw [show i=b by omega,show j=a by omega]
  exact hit.symm

theorem contradiction {V : Type} [Fintype V] {G : SimpleGraph V} {v : Nat→V} {p cap m code : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 9) (absent : ¬ShortExteriorSplice.ExtendsBy P (9-p))
    (noCycle : ¬(labelled G).HasCycleLength 10)
    (deny : ∀ r,3≤r → r≤7 → ∀ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 → R.vertex (Fin.last r)=Q.vertex (Fin.last 8) →
      (∀ a b,P.vertex a≠R.vertex b) → False)
    (size : p+10≤cap)
    (fixed : ∀ i : Fin (p+1),v i.val=P.vertex i)
    (head : v (p+1)=Q.vertex 0) (tail : v (p+9)=Q.vertex (Fin.last 8))
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j)
    (sound : Sound G v cap m) (legal : valid p m cap code=true) : False := by
  let c := code/16
  unfold valid at legal
  dsimp only at legal
  split at legal
  · simp only [Bool.and_eq_true] at legal
    obtain ⟨checked,closing⟩ := legal
    obtain ⟨low,diff,edges⟩ := trace_sound checked
    let y (i : Fin 10) := v (digit c i.val)
    have small (i : Fin 10) : digit c i.val<cap := (low i.val (by omega)).1
    have once : Function.Injective y := by
      intro i j equal
      have same := inj _ _ (small i) (small j) equal
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (diff _ _ h (by omega) same).elim
      · exact h
      exact (diff _ _ h (by omega) same.symm).elim
    have step (i : Fin 9) : G.Adj (y i.castSucc) (y i.succ) :=
      sound _ _ (small i.castSucc) (small i.succ) (edges i.val i.isLt)
    have finish : G.Adj (y 9) (y 0) := sound _ _ (small 9) (small 0) closing
    let e := Fintype.equivFin V
    apply noCycle
    refine ⟨fun i=>e (y i),e.injective.comp once,?_⟩
    intro i
    have trueStep (a b : Fin 10) (adjacent : G.Adj (y a) (y b)) : (labelled G).Adj (e (y a)) (e (y b)) := by
      change G.Adj (e.symm (e (y a))) (e.symm (e (y b)))
      rwa [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    fin_cases i
    · exact trueStep 0 1 (step 0)
    · exact trueStep 1 2 (step 1)
    · exact trueStep 2 3 (step 2)
    · exact trueStep 3 4 (step 3)
    · exact trueStep 4 5 (step 4)
    · exact trueStep 5 6 (step 5)
    · exact trueStep 6 7 (step 6)
    · exact trueStep 7 8 (step 7)
    · exact trueStep 8 9 (step 8)
    exact trueStep 9 0 finish
  split at legal
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
    obtain ⟨⟨⟨⟨⟨lo,hi⟩,l⟩,r⟩,checked⟩,safe⟩ := legal
    obtain ⟨low,diff,edges⟩ := trace_sound checked
    let d := code%16-7
    let tag (i : Fin (d+1)) := digit c i.val
    have small (i : Fin (d+1)) : tag i<cap := (low i.val (by have:=i.isLt;unfold d at this;omega)).1
    have unique : Function.Injective (fun i=>v (tag i)) := by
      intro i j eq
      have same := inj _ _ (small i) (small j) eq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (diff _ _ h (by have:=j.isLt;unfold d at this;omega) same).elim
      · exact h
      exact (diff _ _ h (by have:=i.isLt;unfold d at this;omega) same.symm).elim
    let R : Path G.Adj (d+1) :=
      ⟨fun i=>v (tag i),unique,fun i=>sound _ _ (small i.castSucc) (small i.succ) (edges i.val i.isLt)⟩
    apply deny d lo hi R
    · change v (digit c 0)=Q.vertex 0
      rw [show digit c 0=p+1 from l]
      exact head
    · change v (digit c d)=Q.vertex (Fin.last 8)
      rw [show digit c d=p+9 from r]
      exact tail
    intro i j e
    change P.vertex i=v (tag j) at e
    rw [←fixed i] at e
    have mismatch := inj _ _ (by omega) (small j) e
    have big : p<tag j := safe j
    omega
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at legal
  obtain ⟨⟨⟨bound,l⟩,r⟩,checked⟩ := legal
  obtain ⟨low,diff,edges⟩ := trace_sound checked
  let tag (i : Fin (p+(1+code%16)+1)) := digit c i.val
  have small (i : Fin (p+(1+code%16)+1)) : tag i<cap := (low i.val (by have:=i.isLt;omega)).1
  have unique : Function.Injective (fun i=>v (tag i)) := by
    intro i j eq
    have same := inj _ _ (small i) (small j) eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (diff _ _ h (by have:=j.isLt;omega) same).elim
    · exact h
    exact (diff _ _ h (by have:=i.isLt;omega) same.symm).elim
  let R : Path G.Adj (p+(1+code%16)+1) :=
    ⟨fun i=>v (tag i),unique,fun i=>sound _ _ (small i.castSucc) (small i.succ)
      (edges i.val (by have:=i.isLt;omega))⟩
  apply absent
  refine ⟨1+code%16,by omega,by omega,R,?_,?_⟩
  · change v (digit c 0)=P.vertex 0
    rw [show digit c 0=0 from l]
    exact fixed 0
  change v (digit c (p+(1+code%16)))=P.vertex (Fin.last p)
  rw [show p+(1+code%16)=p+1+code%16 by omega,show digit c (p+1+code%16)=p from r]
  exact fixed (Fin.last p)
#print axioms contradiction
end Erdos556External.C10EightTrace
namespace Erdos556External.C10EightCount
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C10EightTrace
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
end Erdos556External.C10EightCount

namespace Erdos556External.C10EightProof
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C10EightTrace C10EightCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Rows (p k : Nat) := Fin k→Fin (p+10)

def put (m i j : Nat) : Nat := m ||| pair i j

def External {p k : Nat} (m : Nat) (r : Rows p k) (data : Fin k→Fin k→Nat) : Prop :=
  (∀ a : Fin (p+11),arc m a.val (p+10)=false ∧ arc m (p+10) a.val=false) ∧
  ∀ i j : Fin k,i<j→valid p (put (put m (r i).val (p+10)) (r j).val (p+10)) (p+11) (data i j)=true

instance {p k : Nat} (m : Nat) (r : Rows p k) (data : Fin k→Fin k→Nat) :
    Decidable (External (p:=p) m r data) := by unfold External;infer_instance

def Internal {p k : Nat} (m cap : Nat) (r : Rows p k) (code : Fin k→Fin (p+10)→Nat)
    (block : Fin k→Fin (p+10)→Fin k→Fin (p+10)→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin (p+10),
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin (p+10),code h l=c →
        (i=h ∧ j=l) ∨ valid p (put M (r h).val l.val) (p+10) (block i j h l)=true
    else a=j ∨ valid p M (p+10) (c-cap)=true

instance {p k : Nat} (m cap : Nat) (r : Rows p k) (code : Fin k→Fin (p+10)→Nat)
    (block : Fin k→Fin (p+10)→Fin k→Fin (p+10)→Nat) : Decidable (Internal (p:=p) m cap r code block) := by
  unfold Internal
  infer_instance

structure Board {V : Type} [Fintype V] (G : SimpleGraph V) (v : Nat→V) (p δ : Nat) : Prop where
  roof : p≤7
  minimum : ∀ x,δ≤degree G.Adj x
  inj : ∀ i j,i<(p+10)→j<(p+10)→v i=v j→i=j
  impossible : ∀ {w : Nat→V} {cap m code : Nat},
    p+10≤cap → (∀ i,i<p+10 → w i=v i) →
    (∀ i j,i<cap→j<cap→w i=w j→i=j) → Sound G w cap m → valid p m cap code=true → False
  margin : Fintype.card V+1≤4*δ

theorem score {V : Type} [Fintype V] {p δ k m cap : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v p δ)
    (cost : cap+Fintype.card V<k*δ+(p+10))
    (r : Rows p k) (outer : Fin k→Fin k→Nat) (cert : External (p:=p) m r outer)
    (code : Fin k→Fin (p+10)→Nat) (block : Fin k→Fin (p+10)→Fin k→Fin (p+10)→Nat)
    (table : Internal (p:=p) m cap r code block) : Deny G v (p+10) m := by
  intro sound
  have roof := board.roof
  have hit (i : Fin k) (j : Fin (p+10)) (e : G.Adj (v (r i).val) (v j.val)) :
      Sound G v (p+10) (put m (r i).val j.val) :=
    add sound (by have:=j.isLt;omega) (by have:=(r i).isLt;omega) (by omega) e
  have range (i : Fin k) (j : Fin (p+10)) (e : G.Adj (v (r i).val) (v j.val)) : code i j < cap := by
    by_contra high
    have t := table i j
    dsimp only at t
    rw [ite_eq_right high] at t
    rcases t with same|kill
    · rw [same] at e
      exact G.irrefl e
    exact board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (hit _ _ e) kill
  apply total (n:=p+10) G board.minimum v board.inj r cost code range
  · intro i j a b x y eq
    have t := table i j
    dsimp only at t
    rw [ite_eq_left (range i j x)] at t
    rcases t a b eq.symm with same|kill
    · exact same
    exact (board.impossible (Nat.le_refl _) (fun _ _=>rfl) board.inj (add (hit _ _ x) (by have:=b.isLt;omega)
      (by have:=(r a).isLt;omega) (by omega) y) kill).elim
  intro i j lt x far left right
  let w (u : Nat) := if u<(p+10) then v u else x
  have inj : ∀ a b,a<(p+11)→b<(p+11)→w a=w b→a=b := by
    intro a b ha hb eq
    unfold w at eq
    split_ifs at eq with sa sb sb
    · exact board.inj _ _ sa sb eq
    · exact (far ⟨a,sa⟩ eq).elim
    · exact (far ⟨b,sb⟩ eq.symm).elim
    omega
  have lift : Sound G w (p+11) m := by
    intro a b ha hb edge
    have safe : a<(p+10) ∧ b<(p+10) := by
      constructor
      · by_contra no
        rw [show a=(p+10) by omega] at edge
        exact Bool.noConfusion ((cert.1 ⟨b,hb⟩).2.symm.trans edge)
      by_contra no
      rw [show b=(p+10) by omega] at edge
      exact Bool.noConfusion ((cert.1 ⟨a,ha⟩).1.symm.trans edge)
    unfold w
    rw [ite_eq_left safe.1,ite_eq_left safe.2]
    exact sound _ _ safe.1 safe.2 edge
  have known (a : Fin k) (e : G.Adj (v (r a).val) x) : G.Adj (w (r a).val) (w (p+10)) := by
    unfold w
    rw [ite_eq_left (r a).isLt,ite_eq_right (lt_irrefl _)]
    exact e
  exact board.impossible (w:=w) (by omega) (fun i h=>by unfold w;rw [ite_eq_left h]) inj
    (add (add lift (by omega) (by have:=(r i).isLt;omega) (by omega) (known i left))
      (by omega) (by have:=(r j).isLt;omega) (by omega) (known j right)) (cert.2 i j lt)

#print axioms score
end Erdos556External.C10EightProof



namespace Erdos556External.C10EightPlan
open C10EightTrace C10EightCount C10EightProof
open SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000


namespace X4_0
private def r (i : Fin 4) : Fin 14 := ⟨(368801 >>> (5*i.val) &&& 31)%14,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 70364400129 else
  if z=2 then 2487289804718596 else
  if z=3 then 75906122241 else
  if z=6 then 7359062219870 else
  if z=7 then 224582747 else
  if z=11 then 7359128783966 else
  0
private def code (a : Fin 4) (b : Fin 14) : Nat :=
  30999834460898108889690168906563234421288076647505937802345545057259362722228868402415149538812886757146257292674571394852326186778935097072714331596133801941737949774468822987246998765026692428642948572621979097805494428235061092375347836368761775846573081282593776342427657553772874647047312408441918266770737025704097289325468879192565044727235613885988614505864507498233889923550200633290841885792590436671954478943013506407716858823751383403923440126806824403889586804895541302841336586545514155140508629912452665208146149082002876674487977940017272489478763105040635885912788840488418769303442256271411321869773297717489635796260998595040954296543455831628594191122426678759101035979121880973882419191763295545498003335479623046517495105733023722916198464887992268953650566495852599585220312725190492824055480890803574046191974184593000429883804831317134732553976558130791893337773314683205666811657385395880688002192484053753323635805409148765970490540893457680785370335987806087249675063912198161700006513593050735395186697544035281887431243908325195466996900167680 >>> (64*(14*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 14) (c : Fin 4) (d : Fin 14) : Nat :=
  let x := 14*a.val+b.val
  let y := 14*c.val+d.val
  let z := 100*min x y+max x y
  if z=316 then 2198374912 else
  if z=417 then 2165361152 else
  if z=1326 then 2251660397058 else
  if z=2742 then 2483353987749380 else
  0
private theorem outside_ok : External (p:=4) 113521002311934763821166226175360822675349941897148972669472079926091055154 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=4) 113521002311934763821166226175360822675349941897148972669472079926091055154 12 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 4 δ) : Deny G v 14 113521002311934763821166226175360822675349941897148972669472079926091055154 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X4_0

namespace X5_0
private def r (i : Fin 4) : Fin 15 := ⟨(436449 >>> (5*i.val) &&& 31)%15,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 90212591586306 else
  if z=2 then 2893045063467523 else
  if z=3 then 88288772608 else
  if z=6 then 7926552186478 else
  if z=7 then 241946219 else
  if z=11 then 7928145383022 else
  0
private def code (a : Fin 4) (b : Fin 15) : Nat :=
  3422643511850773302596848642713393447923524556100222323857794802928885051134629797663930427485907216854135389624766019587028841775250114910877959705533244440650296716538257218312394123311696093729650108580985046883558204199877746319612354772627175424130948252944026784066146577060627247026512611164852164138774167597142370755822037201263094935252980357694696121683066086566993775444588341748721284822326406425991061020851735186154326430268445881766641585755989722979748705652346951593204765174047528807366197530877998676186687424354646687964383116093698646368337045717406308001056294365029277651288443278464583985572781100458893164395796187051982770012420044154721983561711186811400366538949695333960590873599039118687893750123230423309512594146329446674818297885315270844664464861068862794833432245272279938930303635516361942759951454805846888750012502461196142569645078027602775262871895827018787051371905468858509897575906925005744692785309560303829510169273741945755247550859239982649972287723718266895763401054353823801600962574928428920700861324818607105308594132442072939583703741702380847268826758906637726964891353897504295878656 >>> (64*(15*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 15) (c : Fin 4) (d : Fin 15) : Nat :=
  let x := 15*a.val+b.val
  let y := 15*c.val+d.val
  let z := 100*min x y+max x y
  if z=519 then 2767085227009 else
  if z=545 then 2767085345281 else
  if z=1415 then 4086512877273609 else
  if z=1451 then 90212591160322 else
  if z=1551 then 88288628224 else
  if z=1945 then 2889109246515715 else
  if z=2949 then 88272391168 else
  0
private theorem outside_ok : External (p:=5) 59401907170882337258848027404018887090960600352361997895061855029031402980245602 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=5) 59401907170882337258848027404018887090960600352361997895061855029031402980245602 13 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 5 δ) : Deny G v 15 59401907170882337258848027404018887090960600352361997895061855029031402980245602 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X5_0

namespace X5_1
private def r (i : Fin 4) : Fin 15 := ⟨(402624 >>> (5*i.val) &&& 31)%15,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 2819143343617 else
  if z=2 then 95887482314242 else
  if z=3 then 8662745630671369 else
  if z=6 then 7926552092270 else
  if z=7 then 241901163 else
  if z=11 then 7926618656366 else
  0
private def code (a : Fin 4) (b : Fin 15) : Nat :=
  3867009245355161976958993890608661665633382382587498294928759933191912128308199724202097849528274134451669636603694115248700268138460314717244203364548104942259621208132050928630152704823813689658759338225342661148189591521922012993858361664129588983537794707814501620539482089648856123230070675925271794742785809315711749580469980930126617431214033393626110889406494522217424587707760163183672497899957606836113318556726764223466127380457485715332101717141021007372353185351280598414892725930381925452269722590374300482803173531124868144820898290004424365584693795122240954474646830844072653973404356498876258679797748171602291879002344435264299701272874265903711978550152242418665375910184518960662483765054182779532551580708728581460489616524992373015659173306998262662545865359288857068617667486168229145779510867415566424462049036653278041261685383246907762479822183951132439315054123576636466718353767773114516428180325341356611254500299210390095028832752241296956537762774471804106573527330388048298650821256279958642250883465742306171266889457774700059169126899260802979327093750810382563491245443615370197861594539149790401195351279375745038 >>> (64*(15*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 15) (c : Fin 4) (d : Fin 15) : Nat :=
  let x := 15*a.val+b.val
  let y := 15*c.val+d.val
  let z := 100*min x y+max x y
  if z=212 then 6954570080076809 else
  if z=319 then 88148051456 else
  if z=328 then 2996377781761 else
  if z=429 then 2992536340481 else
  if z=1446 then 90212590115842 else
  if z=1928 then 95884139856386 else
  0
private theorem outside_ok : External (p:=5) 59517699260119653454271598389027574998813870337372439344992138554910152217329698 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=5) 59517699260119653454271598389027574998813870337372439344992138554910152217329698 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 5 δ) : Deny G v 15 59517699260119653454271598389027574998813870337372439344992138554910152217329698 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X5_1

namespace X6_0
private def r (i : Fin 4) : Fin 16 := ⟨(470273 >>> (5*i.val) &&& 31)%16,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 3467912312655362 else
  if z=2 then 1181140927045657 else
  if z=3 then 3386840973824 else
  if z=6 then 8494042058878 else
  if z=7 then 259264635 else
  if z=11 then 8495635255422 else
  0
private def code (a : Fin 4) (b : Fin 16) : Nat :=
  396315042951746033499782823860099948526716684850026665469493767938421798753037125384786345179133810082745652208350997060302981304357697689911612244340314760734095825666272247418776524378078846933323666717244319939751664978121335749302263224036188392814667443596242628746338653706998333904978854018704813466895230163500987473059511752936771470718888349843545411969245935071279781369261090134429157814481726852458041956594937602549658701538549786477206360936003992286640483928280206441423905084090638541785594789786704158378168734470860141596914602090545090646590915565573576646838083655549770781729931882820753351232192005331776767070295499224218951644486052311264932093619796142987762878063391228574256690107010763215197736765958508507885927183158848466683446502191477337203933484034177866134618068321554031581932636926230644926864201972478229814190334303799656637522123835316092829664027046143953729247424767124732823644542648622160527788821035258236196091789387204399173616414143987655189984724740960531637225294123359533731965480050689448449389861694958095646262955716315450147323499195401866366935102299138378694017851437490243577966375405676791738571388944438335236985048932506269641093818150653622815838699520 >>> (64*(16*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 16) (c : Fin 4) (d : Fin 16) : Nat :=
  let x := 16*a.val+b.val
  let y := 16*c.val+d.val
  let z := 100*min x y+max x y
  if z=338 then 3578041945080322 else
  if z=434 then 4086512704094729 else
  if z=520 then 108320201510401 else
  if z=648 then 3316841176064 else
  if z=1516 then 834759296176137 else
  if z=1555 then 3467912312229378 else
  if z=1655 then 3386840829952 else
  if z=2231 then 3444095615488 else
  if z=2252 then 8116789338802761 else
  if z=3152 then 3386824592896 else
  0
private theorem outside_ok : External (p:=6) 31113352905366531820033797999304136792229263630593906515573177541467645215876521918658 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=6) 31113352905366531820033797999304136792229263630593906515573177541467645215876521918658 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 6 δ) : Deny G v 16 31113352905366531820033797999304136792229263630593906515573177541467645215876521918658 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X6_0

namespace X6_1
private def r (i : Fin 4) : Fin 16 := ⟨(470242 >>> (5*i.val) &&& 31)%16,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 108372267483649 else
  if z=2 then 1762232822325289 else
  if z=3 then 3392730595840 else
  if z=6 then 265438814333 else
  if z=7 then 8102010 else
  if z=11 then 8495635255422 else
  0
private def code (a : Fin 4) (b : Fin 16) : Nat :=
  396315042951746033499782823860099948526716684850026665469493767938421798753037125384786345179133810082745652208350997060302981304357697689911612244340314769179414217974708131483106245690225995668380589847945493541534660871267333360945502700591367693732242069940021852980119907588791998249460090048410954061798880065797559243064144757008325759563059683528749946546507969040627584264594843649111580910007825941193415534643652093818970234680428699571697264611479693211145735973071843380355459891662543950720864949168847289559985639202735171720152962461984105409673701599921575317335757968098400690227652727125634083909683804429457988591853945774544516290862438009757133718484547529215844460420847887331639894516571640559256633221497452329426711786674381564333603749890922013271463086260678741465701738938784779491926833830291519928523544269100229009287984979911363049116014852796613289487937089885902269699240096358083676769720289303194773738127973392295378723907208633799011882695725830941451529393814003325816194133269249917156687021785200582594050347582187920400831780229339818515889140525186432638281819651725586061046532846136695781934860987026045871952567738447649057976373405286808762494189110123530730409558026 >>> (64*(16*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 16) (c : Fin 4) (d : Fin 16) : Nat :=
  let x := 16*a.val+b.val
  let y := 16*c.val+d.val
  let z := 100*min x y+max x y
  if z=30 then 3392725861376 else
  if z=35 then 3474154692592642 else
  if z=419 then 3386616955392 else
  if z=520 then 3385560515072 else
  if z=649 then 106706406965761 else
  if z=1555 then 3467912546468354 else
  if z=2231 then 109661858071041 else
  if z=2253 then 8116789338819673 else
  if z=3035 then 2348251496486457 else
  if z=3153 then 8571952828734553 else
  0
private theorem outside_ok : External (p:=6) 31143707106807558836766914591598254275145551237539166827887636191034089422550969090114 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=6) 31143707106807558836766914591598254275145551237539166827887636191034089422550969090114 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 6 δ) : Deny G v 16 31143707106807558836766914591598254275145551237539166827887636191034089422550969090114 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X6_1

namespace X6_2
private def r (i : Fin 4) : Fin 16 := ⟨(470277 >>> (5*i.val) &&& 31)%16,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 3393162084864 else
  if z=2 then 4086512940025385 else
  if z=3 then 3649556723565058 else
  if z=6 then 8494042058878 else
  if z=7 then 259264635 else
  if z=11 then 8495635255422 else
  0
private def code (a : Fin 4) (b : Fin 16) : Nat :=
  396315042951746033499782823860099948526716684850026665469493767938421798753037125384786345179133810082745652208350997060302981304357697689911612244340314760734095013682015577651520035041070465023159466776673066423776607184300635455152106207837299561246555006878999233571214989212047661536623950453058155204464337390258045441123050238267650717504349035850172941377628790455834847202646139560515295026057953385980570253213327719268340609936294127907834471147040696054037122704072079296111886823825003021815936441851262285672441908104176271171229793324612802656299607473948171965398854118910790716483716902762453774496094180691325873714254173480365983103354317261123032563471635903913974020499352715114524863531665202019503084105508616026997057062671752581916336652350039786365697411920982143648567451748039892168524038336176143822451549096800967634646929718301751873992090085774607282985261621652455387402655314932878863472441617838606608294421879375212608933767295723203855464015237560216249649726374009874550611427404456721015982445815605901813388351980724869866806348655917782289574331261446875134885206373229454545767397538244722780348324952341866574459920123373352772239355316298539538325081838702488462615904267 >>> (64*(16*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 16) (c : Fin 4) (d : Fin 16) : Nat :=
  let x := 16*a.val+b.val
  let y := 16*c.val+d.val
  let z := 100*min x y+max x y
  if z=50 then 3563784309248 else
  if z=122 then 110072548114945 else
  if z=236 then 2928796925232681 else
  if z=332 then 3467348175132162 else
  if z=731 then 3646103569859074 else
  if z=754 then 4086512877276249 else
  if z=1848 then 8116789338735113 else
  if z=1855 then 3563870781952 else
  if z=3154 then 3547244036608 else
  if z=4855 then 3386633214976 else
  0
private theorem outside_ok : External (p:=6) 31204415509689612870233147776186489240978126451440321154788684680250007102563315613762 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=6) 31204415509689612870233147776186489240978126451440321154788684680250007102563315613762 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 6 δ) : Deny G v 16 31204415509689612870233147776186489240978126451440321154788684680250007102563315613762 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X6_2

namespace X7_0
private def r (i : Fin 4) : Fin 17 := ⟨(504065 >>> (5*i.val) &&& 31)%17,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 4049021933735937 else
  if z=2 then 1181158661104153 else
  if z=3 then 126532160602624 else
  if z=6 then 283172872845 else
  if z=7 then 8643210 else
  if z=11 then 9063125127822 else
  0
private def code (a : Fin 4) (b : Fin 17) : Nat :=
  45890146819559377599552098855528891027316166332991812545905790066433703049028780724170143309171439180693582249149066516966391174491635148046352482668289250017310809831890130428762568662294992838923600586512432164821060599766568510144553108717880048199757336031245300423573177911214061051035351433591567913267442582728543421343044268574638320240974716617924281446803843247994011061952360844858458467413820738501382590822839475664122104690847136868527423377797610500693943078726582831763059050449734268367540591702883608120406271961067581575785460665947171884929052719284434398253551547813281091617240750487011328684611667869851374975175751732806115643578313250673513489451963147321785584324661351957105997704620972661739324073310190706216470393089284743569150308849111384971325494569491596410025863302603965355615500141421704617072538883884502225782499257009737564251476258198508576445333772969284130579567230541308244345487687969815674282323332704414217935528215873719623844211572445280572916770899925864344438153223014827000947446409625311040256530433550965744455642424693384102481412322076127693523177701431697052351208098000213783020823773807039886770642299827421219155379934283698890410020798138905298785454542295770128013889701077403093753531620810228794753970497906540962442514572247040 >>> (64*(17*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 17) (c : Fin 4) (d : Fin 17) : Nat :=
  let x := 17*a.val+b.val
  let y := 17*c.val+d.val
  let z := 100*min x y+max x y
  if z=319 then 126531934916608 else
  if z=341 then 4159151573877249 else
  if z=440 then 4053030974587393 else
  if z=537 then 653168078901257 else
  if z=551 then 4048969875594753 else
  if z=635 then 126467649458176 else
  if z=636 then 4046793538162689 else
  if z=723 then 123731098308608 else
  if z=732 then 123731104223232 else
  if z=1016 then 4049028900868097 else
  if z=1020 then 4049022038475265 else
  if z=1033 then 4049029017797121 else
  if z=1222 then 4049094013813249 else
  if z=1255 then 4049028583719425 else
  if z=1620 then 4049028896575489 else
  if z=1633 then 4049021933719553 else
  if z=1941 then 129936874570240 else
  if z=2033 then 4049029014520321 else
  if z=2255 then 8697898968156745 else
  if z=2332 then 4050867193414145 else
  if z=2459 then 127809705509376 else
  if z=3536 then 126531935601152 else
  if z=3751 then 4049022107753985 else
  0
private theorem outside_ok : External (p:=7) 16304400396266251648587393769488818137082688871921759665488579200525617042012618449852039554 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=7) 16304400396266251648587393769488818137082688871921759665488579200525617042012618449852039554 16 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 7 δ) : Deny G v 17 16304400396266251648587393769488818137082688871921759665488579200525617042012618449852039554 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X7_0

namespace X7_1
private def r (i : Fin 4) : Fin 17 := ⟨(504066 >>> (5*i.val) &&& 31)%17,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 4049021941973505 else
  if z=2 then 9788651108632105 else
  if z=3 then 126538587079168 else
  if z=6 then 283172872845 else
  if z=7 then 8643210 else
  if z=11 then 9063125127822 else
  0
private def code (a : Fin 4) (b : Fin 17) : Nat :=
  45890146819559377599552098855528891027316166332991812545905790066433703049028780724170143309171439180693582249149066516966391174491635148046352482668289249528253571369300135980802513949892704984357708226450568223276068592784222074815231928434722122742047851853102788558614549869152079646120529882720027098951518374373109374122627073974930086981022459796377980293794131917023131247083836815175068106544980453821646316602403602277955258374700237458342399935790522789085885365553481089889556608463967619576538541404702337750289380084592198674003052462464584965687522520661550915924205345678015694043191075540377990113097685642042660992412962512057192987823176747154051265194469688158847910052480814347427726346611276684772266295641928268196411675019588268990722149658925311516351645925478280608352119749101788343148636064344357041043481828780654600619907313017807580841228599620655229870652804540280164297131082196042321239888176316755282588803848820963834025968355544833922506521146819580318033304255798609058664335421025420820907588617550488655935583360956285063197024844411936675867053386097356604303635515196491070656556776213708589642629155069221036503316173269224567849442044483947234926469481342436252895101992532396435977181947064167268886120966120643091115468119117350547032511208226829 >>> (64*(17*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 17) (c : Fin 4) (d : Fin 17) : Nat :=
  let x := 17*a.val+b.val
  let y := 17*c.val+d.val
  let z := 100*min x y+max x y
  if z=32 then 126538582344704 else
  if z=41 then 129936874554368 else
  if z=420 then 126531919282688 else
  if z=510 then 126530982904320 else
  if z=521 then 126530862842368 else
  if z=612 then 4047514538476033 else
  if z=633 then 4047356081340929 else
  if z=737 then 3977695550112257 else
  if z=759 then 3977554993742337 else
  if z=1021 then 4049024740000257 else
  if z=1233 then 6954570230597161 else
  if z=1638 then 1410199014494233 else
  if z=1652 then 4049021941563905 else
  if z=2336 then 4050761015132673 else
  if z=2356 then 8697898968157273 else
  if z=3241 then 3507636595318873 else
  if z=3656 then 4049217007944193 else
  if z=3759 then 6954570219604025 else
  if z=3852 then 4049026956902913 else
  0
private theorem outside_ok : External (p:=7) 16312357568048808234861879885459167270524296170356817974166238376626372909097818065714020482 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=7) 16312357568048808234861879885459167270524296170356817974166238376626372909097818065714020482 16 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 7 δ) : Deny G v 17 16312357568048808234861879885459167270524296170356817974166238376626372909097818065714020482 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X7_1

namespace X7_2
private def r (i : Fin 4) : Fin 17 := ⟨(504067 >>> (5*i.val) &&& 31)%17,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 4049022188814849 else
  if z=2 then 2343342451663417 else
  if z=3 then 126727054983680 else
  if z=6 then 283172872845 else
  if z=7 then 8643210 else
  if z=11 then 9063125127822 else
  0
private def code (a : Fin 4) (b : Fin 17) : Nat :=
  45890146819559377599552098855528891027316166332991812545905790066433703049028780724170143309171439180693582249149066516966391174491635148046352482668289249528361762563576411550117768521166480189532527632915024700444820798767376675304623133997373015280012865414046821357505703902277447063629728944609822593280695895038567084810767460791757039752392554509401269278327631536630833108686184303167548336594039117775298920899783401673042999628245252444335178368196326872354148615696562386814086098371742379805013424667726858664458036505513686579791041420005478266755744276584889143023960079863856394588311167796784537613003269827428735393273260481292958476663148763262797082090342143570565958738168964528538468396612179846722982573184387627699747431639413745548119040954776942409465449493455925098006267710604441650944508357638208694966544684207673322916537020336791225726845129820760330963029774844283415111244587793041861656884580216641211663689217751762332586635297992176308144077494650137643403207862313023995391109785165930129240478995438302080186296867899032896016272224022362076904456399053098421597684096578640094821145993379312570151878065267802148818523256136475437578744640594596977368427880258847590174096769003903623703941847791955048540061886690194688838111488500748023686139438170125 >>> (64*(17*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 17) (c : Fin 4) (d : Fin 17) : Nat :=
  let x := 17*a.val+b.val
  let y := 17*c.val+d.val
  let z := 100*min x y+max x y
  if z=32 then 1762079308546569 else
  if z=38 then 4055264321930753 else
  if z=117 then 126531934916608 else
  if z=521 then 126531418489344 else
  if z=610 then 126500900733440 else
  if z=622 then 126497612399104 else
  if z=634 then 4047890868787201 else
  if z=712 then 4000217804341761 else
  if z=733 then 3995714648572417 else
  if z=1022 then 4049094009455105 else
  if z=1034 then 126531939784704 else
  if z=1233 then 6954570231138361 else
  if z=1639 then 1973715903598633 else
  if z=1653 then 4049022175707649 else
  if z=2234 then 126534187931648 else
  if z=2437 then 4086512871834113 else
  if z=2457 then 8697898968157801 else
  if z=3238 then 2929361125824585 else
  if z=3757 then 4054696827847169 else
  if z=3953 then 4049164949815809 else
  if z=5159 then 126531935542784 else
  0
private theorem outside_ok : External (p:=7) 16328271911613921407410852117399865537407510767226934612788961273090264809326750624342343810 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=7) 16328271911613921407410852117399865537407510767226934612788961273090264809326750624342343810 16 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 7 δ) : Deny G v 17 16328271911613921407410852117399865537407510767226934612788961273090264809326750624342343810 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X7_2

namespace X7_3
private def r (i : Fin 4) : Fin 17 := ⟨(504068 >>> (5*i.val) &&& 31)%17,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 4049029551391233 else
  if z=2 then 2924434346943049 else
  if z=3 then 132208288891392 else
  if z=6 then 283172872845 else
  if z=7 then 8643210 else
  if z=11 then 9063125127822 else
  0
private def code (a : Fin 4) (b : Fin 17) : Nat :=
  45890146819559377599552098855528891027316166332991812545905790066433703049028780724170143309171439180693582249149066516966391174491635148046352482668289249528250081345938276720704523159424345794662593252658943384159593844065992325467613019462190997512882924989579274476195402404457050920389474967926826790136946902415764668183736851407501388865398752703740472257594283174101854097394679823721582316855103744931065898768116207293603251142702285903082414124991834162721958643107753559296512939064160701907325130780028516855009205717495066914808016719506551612826677108664919042748703102001067745514734483317171402375714328509576293906680018457319836732028757547743324876220283142133789747063456752008246008613104155588917602897695035620007520189967423266260300935910342026017418175537941289523368575060569859435934450432483359881977887627497075820212711816438424258389811447237573712122575672104956395397025768412845837007125435446939310088695586084510877301123576139589949683361254248082813017748864490544428336572957551610077993782254160263647391874676624075909233531664637860044287508433511182505894103327555563158114657487825105212942225439273353117080010973076057395118767170774593289613095375745276483639103304577290411728417591204646831481840995065080443361022698134413653765564827435019 >>> (64*(17*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 17) (c : Fin 4) (d : Fin 17) : Nat :=
  let x := 17*a.val+b.val
  let y := 17*c.val+d.val
  let z := 100*min x y+max x y
  if z=12 then 2469130126524937 else
  if z=33 then 2343188263633417 else
  if z=132 then 2343188383712281 else
  if z=139 then 4230618689372673 else
  if z=218 then 126531919282688 else
  if z=622 then 126515376849408 else
  if z=634 then 4048457804470273 else
  if z=710 then 125521091920384 else
  if z=723 then 125433581961728 else
  if z=735 then 4012810130096641 else
  if z=1023 then 4050760892973569 else
  if z=1035 then 126532057760256 else
  if z=1233 then 2924430503368777 else
  if z=1640 then 2537232792703033 else
  if z=1654 then 4049029131960833 else
  if z=1738 then 4049026921156609 else
  if z=1758 then 4212459016704001 else
  if z=2234 then 126534187931648 else
  if z=2335 then 126586281722368 else
  if z=3239 then 3509903265290329 else
  if z=3858 then 4212458895475201 else
  if z=4054 then 4053030967738881 else
  if z=5259 then 126531938796032 else
  0
private theorem outside_ok : External (p:=7) 16360100598744147752508796581281262071173939960972743012531258183404299857945063758532706434 r outer := by decide +kernel
private theorem inside_ok : Internal (p:=7) 16360100598744147752508796581281262071173939960972743012531258183404299857945063758532706434 16 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v 7 δ) : Deny G v 17 16360100598744147752508796581281262071173939960972743012531258183404299857945063758532706434 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
#print axioms deny
end X7_3

end Erdos556External.C10EightPlan
namespace Erdos556External.C10Eight
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C10EightTrace C10EightProof C10EightCount C10EightPlan
set_option autoImplicit false
set_option maxHeartbeats 2800000

def Forward (p t a b : Nat) : Prop :=
  (a+1=b ∧ b<p+1) ∨ (a+1=b ∧ p+1≤a) ∨ (a=t ∧ b=p+1) ∨ (a=t+4 ∧ b=p+9) ∨ (a=0 ∧ b=p)
instance (p t a b : Nat) : Decidable (Forward p t a b) := by unfold Forward;infer_instance

def Cover (p t m : Nat) : Prop :=
  ∀ i j : Fin (p+10),arc m i.val j.val=true → Forward p t i.val j.val ∨ Forward p t j.val i.val
instance (p t m : Nat) : Decidable (Cover p t m) := by unfold Cover;infer_instance

theorem impossible {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 9) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ExtendsBy P (9-p)) (i j : Fin (p+1)) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 8)) (P.vertex j))
    (absent : ¬(labelled G).HasCycleLength 10) (link : G.Adj (P.vertex 0) (P.vertex (Fin.last p)))
    (margin : Fintype.card V+1≤4*δ) (lo : 4≤p) (hi : p≤7)
    (deny : ∀ r,3≤r → r≤7 → ∀ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 → R.vertex (Fin.last r)=Q.vertex (Fin.last 8) →
      (∀ a b,P.vertex a≠R.vertex b) → False) : False := by
  let v (t : Nat) := if h:t<p+1 then P.vertex ⟨t,h⟩ else Q.vertex ⟨(t-(p+1))%9,by omega⟩
  have onP (a : Fin (p+1)) : v a.val=P.vertex a := by
    unfold v
    rw [dite_eq_left a.isLt]
  have onQ (a : Fin 9) : v (p+1+a.val)=Q.vertex a := by
    unfold v
    rw [dite_eq_right (show ¬p+1+a.val<p+1 by omega)]
    exact congrArg Q.vertex (Fin.ext (by have:=a.isLt;dsimp;omega))
  have before (a : Nat) (ha : a<p+1) : v a=P.vertex ⟨a,ha⟩ := onP ⟨a,ha⟩
  have after (a : Nat) (lo : p+1≤a) (hi : a<p+10) : v a=Q.vertex ⟨a-(p+1),by omega⟩ := by
    have h := onQ ⟨a-(p+1),by omega⟩
    change v (p+1+(a-(p+1)))=_ at h
    rwa [show p+1+(a-(p+1))=a by omega] at h
  have inj (a b : Nat) (sa : a<p+10) (sb : b<p+10) (eq : v a=v b) : a=b := by
    by_cases ea : a<p+1
    · rw [before _ ea] at eq
      by_cases eb : b<p+1
      · rw [before _ eb] at eq
        exact congrArg Fin.val (P.injective eq)
      rw [after b (by omega) sb] at eq
      exact (apart _ _ eq).elim
    rw [after a (by omega) sa] at eq
    by_cases eb : b<p+1
    · rw [before _ eb] at eq
      exact (apart _ _ eq.symm).elim
    rw [after b (by omega) sb] at eq
    have diff : a-(p+1)=b-(p+1) := congrArg Fin.val (Q.injective eq)
    omega
  have board : Board G v p δ := by
    refine ⟨hi,minimum,inj,?_,margin⟩
    intro w cap mask code size fixed distinct sound cert
    refine C10EightTrace.contradiction P Q noGrowth absent deny size ?_ ?_ ?_ distinct sound cert
    · intro k;exact (fixed k.val (by have:=k.isLt;omega)).trans (onP k)
    · exact (fixed (p+1) (by omega)).trans (onQ 0)
    exact (fixed (p+9) (by omega)).trans (onQ (Fin.last 8))
  have forward {n : Nat} (R : Path G.Adj (n+1)) (a b : Fin (n+1)) (next : a.val+1=b.val) :
      G.Adj (R.vertex a) (R.vertex b) := by
    let t : Fin n := ⟨a.val,by omega⟩
    have f : a=t.castSucc := Fin.ext rfl
    have g : b=t.succ := Fin.ext next.symm
    rw [f,g];exact R.step t
  have first (a b : Nat) (sa : a<p+10) (sb : b<p+10) (valid : Forward p i.val a b) :
      G.Adj (v a) (v b) := by
    rcases valid with ⟨next,lt⟩|⟨next,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨h0,hp⟩
    · rw [before a (by omega),before _ lt]
      exact forward P _ _ next
    · rw [after a h sa,after b (by omega) sb]
      exact forward Q _ _ (by dsimp;omega)
    · rw [onP i,show v (p+1)=Q.vertex 0 from onQ 0]
      exact enter
    · rw [gap,onP j,show v (p+9)=Q.vertex (Fin.last 8) from onQ (Fin.last 8)]
      exact leave.symm
    rw [h0,hp,show v 0=P.vertex 0 from onP 0,show v p=P.vertex (Fin.last p) from onP (Fin.last p)]
    exact link
  have finish (m : Nat) (legal : Cover p i.val m) (bad : Deny G v (p+10) m) : False := by
    apply bad
    intro a b sa sb edge
    rcases legal ⟨a,sa⟩ ⟨b,sb⟩ edge with hit|hit
    · exact first _ _ sa sb hit
    exact (first _ _ sb sa hit).symm
  have shape : p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  rcases shape with rfl|rfl|rfl|rfl
  · have h : i.val=0 := by omega
    exact finish 113521002311934763821166226175360822675349941897148972669472079926091055154 (by rw [h];decide +kernel) (X4_0.deny board)
  · have which : i.val=0 ∨ i.val=1 := by omega
    rcases which with h|h
    · exact finish 59401907170882337258848027404018887090960600352361997895061855029031402980245602 (by rw [h];decide +kernel) (X5_0.deny board)
    · exact finish 59517699260119653454271598389027574998813870337372439344992138554910152217329698 (by rw [h];decide +kernel) (X5_1.deny board)
  · have which : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases which with h|h|h
    · exact finish 31113352905366531820033797999304136792229263630593906515573177541467645215876521918658 (by rw [h];decide +kernel) (X6_0.deny board)
    · exact finish 31143707106807558836766914591598254275145551237539166827887636191034089422550969090114 (by rw [h];decide +kernel) (X6_1.deny board)
    · exact finish 31204415509689612870233147776186489240978126451440321154788684680250007102563315613762 (by rw [h];decide +kernel) (X6_2.deny board)
  · have which : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases which with h|h|h|h
    · exact finish 16304400396266251648587393769488818137082688871921759665488579200525617042012618449852039554 (by rw [h];decide +kernel) (X7_0.deny board)
    · exact finish 16312357568048808234861879885459167270524296170356817974166238376626372909097818065714020482 (by rw [h];decide +kernel) (X7_1.deny board)
    · exact finish 16328271911613921407410852117399865537407510767226934612788961273090264809326750624342343810 (by rw [h];decide +kernel) (X7_2.deny board)
    · exact finish 16360100598744147752508796581281262071173939960972743012531258183404299857945063758532706434 (by rw [h];decide +kernel) (X7_3.deny board)

#print axioms impossible
end Erdos556External.C10Eight
