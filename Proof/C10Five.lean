module
import all Erdos556External.TriangleEvenCycle116
import all ShortExteriorSplice
namespace Erdos556External.C10FiveTrace
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 1700000

def arc (m i j : Nat) : Bool := m.testBit (15*i+j)
def pair (i j : Nat) : Nat := (1 <<< (15*i+j)) ||| (1 <<< (15*j+i))
def digit (code i : Nat) := (code >>> (5*i)) &&& 31

def trace (m cap code k taken : Nat) : Bool :=
  let v := digit code k
  decide (v<cap) && !taken.testBit v &&
  match k with
  | 0 => true
  | k+1 => arc m (digit code k) (digit code (k+1)) &&
      trace m cap code k (taken ||| (1 <<< (digit code (k+1))))

def valid (m cap code : Nat) : Bool :=
  let c := code/3
  if code%3=2 then
    trace m cap c 9 0 && arc m (digit c 9) (digit c 0)
  else
    let d := 8+code%3
    (digit c 0==0) && (digit c d==7) && trace m cap c d 0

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
    (sound : Sound G v cap m) (hi : b<15) (lo : a<15) (size : cap≤15)
    (hit : G.Adj (v a) (v b)) : Sound G v cap (m ||| pair a b) := by
  intro i j short small edge
  unfold arc pair at edge
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_or,Bool.or_eq_true_iff] at edge
  rcases edge with edge|edge|edge
  · exact sound _ _ short small edge
  · have eq : 15*i+j=15*a+b := by
      simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
      omega
    rwa [show i=a by omega,show j=b by omega]
  have eq : 15*i+j=15*b+a := by
    simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
    omega
  rw [show i=b by omega,show j=a by omega]
  exact hit.symm

theorem contradiction {V : Type} [Fintype V] {G : SimpleGraph V} {v : Nat→V} {cap m code : Nat}
    (P : Path G.Adj 8) (absent : ¬ShortExteriorSplice.ExtendsBy P 2)
    (noCycle : ¬(labelled G).HasCycleLength 10)
    (first : v 0=P.vertex 0) (last : v 7=P.vertex 7)
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j)
    (sound : Sound G v cap m) (legal : valid m cap code=true) : False := by
  let c := code/3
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
  rename_i len
  simp only [Bool.and_eq_true,beq_iff_eq] at legal
  obtain ⟨⟨l,r⟩,checked⟩ := legal
  obtain ⟨low,diff,edges⟩ := trace_sound checked
  let tag (i : Fin (7+(1+code%3)+1)) := digit c i.val
  have small (i : Fin (7+(1+code%3)+1)) : tag i<cap := (low i.val (by have:=i.isLt;omega)).1
  have unique : Function.Injective (fun i=>v (tag i)) := by
    intro i j eq
    have same := inj _ _ (small i) (small j) eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (diff _ _ h (by have:=j.isLt;omega) same).elim
    · exact h
    exact (diff _ _ h (by have:=i.isLt;omega) same.symm).elim
  let R : Path G.Adj (7+(1+code%3)+1) :=
    ⟨fun i=>v (tag i),unique,fun i=>sound _ _ (small i.castSucc) (small i.succ)
      (edges i.val (by have:=i.isLt;omega))⟩
  apply absent
  refine ⟨1+code%3,by omega,by omega,R,?_,?_⟩
  · change v (digit c 0)=P.vertex 0
    rw [show digit c 0=0 from l]
    exact first
  change v (digit c (7+(1+code%3)))=P.vertex 7
  rw [show 7+(1+code%3)=8+code%3 by omega,show digit c (8+code%3)=7 from r]
  exact last

#print axioms contradiction
end Erdos556External.C10FiveTrace

namespace Erdos556External.C10FiveCount
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C10FiveTrace
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000

def Off {V : Type} (G : SimpleGraph V) (v : Nat→V) (m : Nat) : Prop :=
  ∀ i j,i<14→j<14→arc m i j=true→¬G.Adj (v i) (v j)

def Deny {V : Type} (G : SimpleGraph V) (v : Nat→V) (m f : Nat) : Prop :=
  Sound G v 14 m → Off G v f → False

theorem branch {V : Type} {G : SimpleGraph V} {v : Nat→V} {m f : Nat}
    (a b : Nat) (lo : a<14) (hi : b<14)
    (yes : Deny G v (m ||| pair a b) f)
    (no : Deny G v m (f ||| pair a b)) : Deny G v m f := by
  intro sound off
  by_cases hit : G.Adj (v a) (v b)
  · exact yes (add sound (by omega) (by omega) (by decide) hit) off
  apply no sound
  intro i j short small edge valid
  unfold arc pair at edge
  rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_or,Bool.or_eq_true_iff] at edge
  rcases edge with edge|edge|edge
  · exact off _ _ short small edge valid
  · have eq : 15*i+j=15*a+b := by
      simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
      omega
    rw [show i=a by omega,show j=b by omega] at valid
    exact hit valid
  have eq : 15*i+j=15*b+a := by
    simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero] at edge
    omega
  rw [show i=b by omega,show j=a by omega] at valid
  exact hit valid.symm

def Far {V : Type} (v : Nat→V) (x : V) : Prop := ∀ i : Fin 14,v i.val≠x

private theorem count {V : Type} [Fintype V] (v : Nat→V)
    (inj : ∀ i j,i<14→j<14→v i=v j→i=j) :
    Fintype.card {x : V // Far v x}+14≤Fintype.card V := by
  classical
  let Z := {x : V // Far v x}
  let send : Z ⊕ Fin 14 → V := Sum.elim Subtype.val (fun i=>v i.val)
  have once : Function.Injective send := by
    intro a b eq
    rcases a with x|i <;> rcases b with y|j
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (x.property j eq.symm).elim
    · exact (y.property i eq).elim
    exact congrArg Sum.inr (Fin.ext (inj _ _ i.isLt j.isLt eq))
  have bound := Fintype.card_le_of_injective send once
  rwa [Fintype.card_sum,Fintype.card_fin] at bound

def Cell (k : Nat) := Fin k × Fin 14

theorem total {V : Type} [Fintype V] {k δ cap : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (v : Nat→V)
    (inj : ∀ i j,i<14→j<14→v i=v j→i=j)
    (r : Fin k→Fin 14) (cost : cap+Fintype.card V<k*δ+14)
    (label : Fin k→Fin 14→Nat)
    (range : ∀ (i : Fin k) (j : Fin 14),G.Adj (v (r i).val) (v j.val)→label i j < cap)
    (unique : ∀ (i : Fin k) (j : Fin 14) (a : Fin k) (b : Fin 14),G.Adj (v (r i).val) (v j.val)→G.Adj (v (r a).val) (v b.val)→
      label i j=label a b→i=a ∧ j=b)
    (outside : ∀ i j,i<j → ∀ x,Far v x→G.Adj (v (r i).val) x→¬G.Adj (v (r j).val) x) : False := by
  classical
  let Z := {x : V // Far v x}
  let D := Σ i : Fin k,{x : V // G.Adj (v (r i).val) x}
  have select (d : D) : ∃ z : Fin cap ⊕ Z,
      (∃ j : Fin 14,∃ a : Fin cap,z=Sum.inl a ∧ v j.val=d.2.val ∧ a.val=label d.1 j) ∨
      (∃ x : Z,z=Sum.inr x ∧ x.val=d.2.val) := by
    by_cases far : Far v d.2.val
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
  change Fintype.card Z+14≤Fintype.card V at order
  omega

#print axioms total
end Erdos556External.C10FiveCount

namespace Erdos556External.C10FiveProof
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C10FiveTrace C10FiveCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Position (k : Nat) := Fin k × Fin 14
abbrev Rows (k : Nat) := Fin k→Fin 14

def put (m i j : Nat) : Nat := m ||| pair i j

def External {k : Nat} (m : Nat) (r : Rows k) (data : Fin k→Fin k→Nat) : Prop :=
  (∀ a : Fin 15,arc m a.val 14=false ∧ arc m 14 a.val=false) ∧
  ∀ i j : Fin k,i<j→valid (put (put m (r i).val 14) (r j).val 14) 15 (data i j)=true

instance {k : Nat} (m : Nat) (r : Rows k) (data : Fin k→Fin k→Nat) :
    Decidable (External m r data) := by unfold External;infer_instance

def Internal {k : Nat} (m f cap : Nat) (r : Rows k) (code : Fin k→Fin 14→Nat)
    (block : Fin k→Fin 14→Fin k→Fin 14→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin 14,
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin 14,code h l=c →
        (i=h ∧ j=l) ∨ valid (put M (r h).val l.val) 14 (block i j h l)=true
    else a=j ∨ arc f a.val j.val=true ∨ valid M 14 (c-cap)=true

instance {k : Nat} (m f cap : Nat) (r : Rows k) (code : Fin k→Fin 14→Nat)
    (block : Fin k→Fin 14→Fin k→Fin 14→Nat) : Decidable (Internal m f cap r code block) := by
  unfold Internal
  infer_instance

structure Board {V : Type} [Fintype V] (G : SimpleGraph V) (v : Nat→V) (δ : Nat) : Prop where
  minimum : ∀ x,δ≤degree G.Adj x
  inj : ∀ i j,i<14→j<14→v i=v j→i=j
  impossible : ∀ {w : Nat→V} {cap m code : Nat},
    w 0=v 0 → w 7=v 7 →
    (∀ i j,i<cap→j<cap→w i=w j→i=j) → Sound G w cap m → valid m cap code=true → False
  margin : Fintype.card V+1≤4*δ

theorem score {V : Type} [Fintype V] {δ k m f cap : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ)
    (cost : cap+Fintype.card V<k*δ+14)
    (r : Rows k) (outer : Fin k→Fin k→Nat) (cert : External m r outer)
    (code : Fin k→Fin 14→Nat) (block : Fin k→Fin 14→Fin k→Fin 14→Nat)
    (table : Internal m f cap r code block) : Deny G v m f := by
  intro sound off
  have hit (i : Fin k) (j : Fin 14) (e : G.Adj (v (r i).val) (v j.val)) :
      Sound G v 14 (put m (r i).val j.val) :=
    add sound (by have:=j.isLt;omega) (by have:=(r i).isLt;omega) (by decide) e
  have range (i : Fin k) (j : Fin 14) (e : G.Adj (v (r i).val) (v j.val)) : code i j < cap := by
    by_contra high
    have t := table i j
    dsimp only at t
    rw [ite_eq_right high] at t
    rcases t with same|forbid|kill
    · rw [same] at e
      exact G.irrefl e
    · exact off _ _ (r i).isLt j.isLt forbid e
    exact board.impossible rfl rfl board.inj (hit _ _ e) kill
  apply total G board.minimum v board.inj r cost code range
  · intro i j a b x y eq
    have t := table i j
    dsimp only at t
    rw [ite_eq_left (range i j x)] at t
    rcases t a b eq.symm with same|kill
    · exact same
    exact (board.impossible rfl rfl board.inj (add (hit _ _ x) (by have:=b.isLt;omega)
      (by have:=(r a).isLt;omega) (by decide) y) kill).elim
  intro i j lt x far left right
  let w (u : Nat) := if u<14 then v u else x
  have inj : ∀ a b,a<15→b<15→w a=w b→a=b := by
    intro a b ha hb eq
    unfold w at eq
    split_ifs at eq with sa sb sb
    · exact board.inj _ _ sa sb eq
    · exact (far ⟨a,sa⟩ eq).elim
    · exact (far ⟨b,sb⟩ eq.symm).elim
    omega
  have lift : Sound G w 15 m := by
    intro a b ha hb edge
    have safe : a<14 ∧ b<14 := by
      constructor
      · by_contra no
        rw [show a=14 by omega] at edge
        exact Bool.noConfusion ((cert.1 ⟨b,hb⟩).2.symm.trans edge)
      by_contra no
      rw [show b=14 by omega] at edge
      exact Bool.noConfusion ((cert.1 ⟨a,ha⟩).1.symm.trans edge)
    unfold w
    rw [ite_eq_left safe.1,ite_eq_left safe.2]
    exact sound _ _ safe.1 safe.2 edge
  have known (a : Fin k) (e : G.Adj (v (r a).val) x) : G.Adj (w (r a).val) (w 14) := by
    change G.Adj (w (r a).val) x
    unfold w
    rw [ite_eq_left (r a).isLt]
    exact e
  exact board.impossible (w:=w) rfl rfl inj
    (add (add lift (by decide) (by have:=(r i).isLt;omega) (by decide) (known i left))
      (by decide) (by have:=(r j).isLt;omega) (by decide) (known j right)) (cert.2 i j lt)

#print axioms score
end Erdos556External.C10FiveProof


namespace Erdos556External.C10FivePlan
open C10FiveTrace C10FiveCount C10FiveProof
open SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000


namespace X0_0
private def r (i : Fin 4) : Fin 14 := ⟨(402497 >>> (5*i.val) &&& 31)%14,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 23724737931360 else
  if z=2 then 1508497916568773 else
  if z=3 then 23724770371680 else
  if z=6 then 759191613828865 else
  if z=7 then 759192651896929 else
  if z=11 then 759192651919105 else
  0
private def code (a : Fin 4) (b : Fin 14) : Nat :=
  29558526272343668532857088258753034602811256324821589845641111966341968367206749774540444026979822573066292400428242183399177123421584186971377732300663930153944542628378965830447156238327565888435471544906788661124493244202674918777049525758609149462702269281563784680086488053789613027980026214063970138003679036915912492703436960651036722521043349535345489086937585013463901828493523377496206930391768043841093092908503178169349851791525554072983846466769679610613279032594804048258550558845587600616275648058210001434145152228544881101451304224549065298840711579660547492190784772799197838550712741496174253954914937349164359478034499683086350414769446433594711418238229669073753932179789604957173671539988036556325078163480099306912423862851126319120988255081285177773173156051188404075666000871340986624577550041482799037303821856743555070175911186485765568682514678954309424583463712133952806829928467017015745324701769494031702442881313767270691790632494840397040229132682654525936244597491800545279831821838900961173067544744952316585741493946009255936 >>> (64*(14*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 14) (c : Fin 4) (d : Fin 14) : Nat :=
  let x := 14*a.val+b.val
  let y := 14*c.val+d.val
  let z := 100*min x y+max x y
  if z=407 then 742625785114369 else
  if z=434 then 759624094691425 else
  if z=612 then 23712684273408 else
  if z=632 then 23711651884800 else
  if z=633 then 758772859924225 else
  if z=650 then 758772860719873 else
  if z=734 then 742386589855489 else
  if z=1232 then 759192242688097 else
  if z=1233 then 23725264146528 else
  if z=1250 then 759191612560129 else
  if z=1321 then 745615082352385 else
  if z=1327 then 23724737928288 else
  if z=1941 then 759185177571073 else
  if z=1942 then 23724536799360 else
  if z=2022 then 650266808381192 else
  if z=2031 then 650266808380712 else
  if z=2049 then 24368989673568 else
  if z=2127 then 23339022118656 else
  if z=2231 then 759191635236961 else
  if z=2249 then 24363163981920 else
  if z=3149 then 24363163490400 else
  if z=3233 then 23725244455008 else
  if z=3250 then 759192242688769 else
  if z=3350 then 23725264147200 else
  if z=4142 then 759192642095233 else
  0
private theorem outside_ok : External 206507231681074799179192724608109952632055844787843315884261762 r outer := by decide +kernel
private theorem inside_ok : Internal 206507231681074799179192724608109952632055844787843315884261762 0 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 206507231681074799179192724608109952632055844787843315884261762 0 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
end X0_0

theorem refute0 {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 206507231681074799179192724608109952632055844787843315884261762 0 := by
  exact X0_0.deny board

#print axioms refute0
end Erdos556External.C10FivePlan

namespace Erdos556External.C10FivePlan
open C10FiveTrace C10FiveCount C10FiveProof
open SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000


namespace X1_0
private def r (i : Fin 4) : Fin 14 := ⟨(402662 >>> (5*i.val) &&& 31)%14,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 24552696748128 else
  if z=2 then 23754247870752 else
  if z=3 then 760145926545505 else
  if z=6 then 330388961353826 else
  if z=7 then 786330644944993 else
  if z=11 then 759221548081249 else
  0
private def code (a : Fin 4) (b : Fin 14) : Nat :=
  29558526272343668532628178127324856999109500918802422908228563524438336050812566560194004574183689419151415755106378537771326791384877724041728378640217522148177148133213168150066968269293467458296195412119435373107961992649246628604517672359086870118756120045830075211634519885372977996267227206194968007016932843384516159970953203280929494764691945590356397343462692322175803039609271527128271497735756099732267502796914353085931497391988774656776064928653696696657173698319195123562253704135849028055764288592961983961761730966448796078898606396080327451616177036949906906903432833716490941195262633905613485004349088469011787031398994973780873175883844863286285889191642372678304010079035711179197160721715059226769521989498713943744872621750308901679640376145420912452247139685863754651627928972900014624838868639456974642103141905260890635633866895472726251625485397544223914912010732077172289278595738684347040814085454258928616349145520161710819206725010380553467093718971376844594066795901330694844692649706782084085845898609458202357056221923876135023 >>> (64*(14*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 14) (c : Fin 4) (d : Fin 14) : Nat :=
  let x := 14*a.val+b.val
  let y := 14*c.val+d.val
  let z := 100*min x y+max x y
  if z=104 then 647071352712965 else
  if z=308 then 660668048194955 else
  if z=344 then 758985691109473 else
  if z=844 then 759517690337377 else
  if z=916 then 745791529279585 else
  if z=942 then 1310054003349794 else
  if z=1642 then 23299958474880 else
  if z=1722 then 766221164461451 else
  if z=1834 then 752601608067361 else
  0
private theorem outside_ok : External 207310700703204294316963706983508530027708384276956286397087882 r outer := by decide +kernel
private theorem inside_ok : Internal 207310700703204294316963706983508530027708384276956286397087882 0 13 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 207310700703204294316963706983508530027708384276956286397087882 0 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
end X1_0

namespace X1_1
private def r (i : Fin 4) : Fin 14 := ⟨(402530 >>> (5*i.val) &&& 31)%14,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 23724739074144 else
  if z=2 then 1508497916670248 else
  if z=3 then 23725673355360 else
  if z=6 then 759191651082337 else
  if z=7 then 759221547472993 else
  if z=11 then 759221548081249 else
  0
private def code (a : Fin 4) (b : Fin 14) : Nat :=
  29558526272343668532857088258753034602811256324841020279222102487460182290592514393632268170208547502332550805482902275993606574459328476379123225646325464458358498807086286684261332504693636785550582620979189558643013215134258322638403704913870239226862911533819949908642664480981347260352197239221869136342583986544438989044700730946825727588655988547608972549892298027322172823935582841092614080349040017258708176400803829109195221297631931560396010823258334566155601033003733150386635479406529806962637762931840275824505227345871443885873683606493050300013684944941495758081015526880604672260418362303026569533900333634739841740193256414437439858573699163108284761209027180892828664659044549597043610311065259480930524815340837485201924929805231856489564851610249868207387625193199720808993196399299405905410633354517991642874485702417296051232970320215581433856662202151034499722233465840598721373073586128072884356128390917009304382028522962278104384997021818830605278312350245834897455485524842098439946992718255673809539215566878425270875960598635479048 >>> (64*(14*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 14) (c : Fin 4) (d : Fin 14) : Nat :=
  let x := 14*a.val+b.val
  let y := 14*c.val+d.val
  let z := 100*min x y+max x y
  if z=5 then 228978731114594 else
  if z=32 then 23724757355712 else
  if z=532 then 759185177174113 else
  if z=713 then 746848707797089 else
  if z=742 then 23299958474880 else
  if z=743 then 23305985986656 else
  if z=1227 then 759191648213089 else
  if z=1235 then 1303981786116392 else
  if z=1342 then 23724737929344 else
  if z=1343 then 759191613739105 else
  if z=2033 then 23718302441568 else
  if z=2044 then 758985691109473 else
  if z=2050 then 758985691127905 else
  if z=2122 then 759221538746123 else
  if z=2141 then 23412411850848 else
  if z=2241 then 759221226608737 else
  if z=2735 then 769626102601825 else
  if z=3344 then 759208452692065 else
  if z=3350 then 759208452710497 else
  if z=4243 then 23724737892480 else
  if z=4450 then 759191613628513 else
  0
private theorem outside_ok : External 207310700703204294316963706983508530027708384276921102024999042 r outer := by decide +kernel
private theorem inside_ok : Internal 207310700703204294316963706983508530027708384276921102024999042 35184372088840 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 207310700703204294316963706983508530027708384276921102024999042 35184372088840 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
end X1_1

theorem refute1 {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 207310700703204294316963706983508530027708384276921102024999042 0 := by
  refine branch 0 3 (by decide) (by decide) (X1_0.deny board) ?_
  exact X1_1.deny board

#print axioms refute1
end Erdos556External.C10FivePlan

namespace Erdos556External.C10FivePlan
open C10FiveTrace C10FiveCount C10FiveProof
open SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000


namespace X2_0
private def r (i : Fin 4) : Fin 14 := ⟨(368672 >>> (5*i.val) &&& 31)%14,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 23724737892672 else
  if z=2 then 760042847331649 else
  if z=3 then 1515088106532962 else
  if z=6 then 759191613253729 else
  if z=7 then 1515306958070981 else
  if z=11 then 760042859796577 else
  0
private def code (a : Fin 4) (b : Fin 14) : Nat :=
  3209378312050415580294395393777195425336154859170771717529417715570635937556367727396989312400825559525622123829500338512207265661251050776990468161975978103816755407557272562439928886537562449693769824681228632026299758272290387974487308693768368842747860576795846445112060363187044332961690336323118870104260682616905104933898543869473832906940361702809139377118211241571484027566346136386449517441682519980921786599896773238033901308556079465332328442702204232359617666123916270828076266083732188619731336198802534861534557500249705653615458035872721408738086276230449325622539662087546361683948746065221179175682698441291269025148896795311635782032085174698197699239995318432669958661820785941039237070325160880828145737912316725103800165460422538811424288710248417342269495978636246157959309563944586254847289304270713047854428021222818598337922763371008370066904086600008820939336412621373838020311016503387717286114966995523785862368550215530766880372181414383419195242863376499395377265975559058513244539054832225491856720083139269362557426548186236559524381920854030 >>> (64*(14*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 14) (c : Fin 4) (d : Fin 14) : Nat :=
  let x := 14*a.val+b.val
  let y := 14*c.val+d.val
  let z := 100*min x y+max x y
  if z=325 then 23751338078496 else
  if z=432 then 760042847330689 else
  if z=443 then 760042818315649 else
  if z=526 then 760041814929889 else
  if z=535 then 766221164464609 else
  if z=1334 then 23734927824096 else
  if z=1720 then 677473070881061 else
  if z=2635 then 439346997987461 else
  if z=3243 then 759192138777697 else
  0
private theorem outside_ok : External 208917638747463284592505671734315825095379151398028204405588098 r outer := by decide +kernel
private theorem inside_ok : Internal 208917638747463284592505671734315825095379151398028204405588098 0 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 208917638747463284592505671734315825095379151398028204405588098 0 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
end X2_0

namespace X2_1
private def r (i : Fin 4) : Fin 14 := ⟨(402563 >>> (5*i.val) &&& 31)%14,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 23724772595808 else
  if z=2 then 1508497916771723 else
  if z=3 then 23751347705952 else
  if z=6 then 759192742533217 else
  if z=7 then 760043129837665 else
  if z=11 then 760043146057825 else
  0
private def code (a : Fin 4) (b : Fin 14) : Nat :=
  29558526272343668532857088258753034602811256325393452106539159172874396009867593683097796682414211966570947047792439729449939682900841350823377207795597588468639170807263579433169519705781660491277491955306867547595836504848716459071938042375889793668483517188526105578257500186484115261264077867723162736679377534131976698393990758644218454653916916114932541188351279085400562052064594489228409626966727259691972393535878322106148290859034691255176402843348611143511879110517650259976395231599344498198043084742482570932227958740364418867672554556453496062595753972440124345958482076864569669311216780135938592973537746279681266962584982902660580013608141787756279376195292776378653781967202939765114651118280620448434516343117139966140600426580898948520772732624546052556294949300215194295497605354613589421735106731334978078092546864112558609760370850551959986527412082338759501069844641237132515656667527117136164827112249644925039958325219265754058150437768264182105147925602368054158187116795536993068096342277090895520488119070883778378449315593138995209 >>> (64*(14*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 14) (c : Fin 4) (d : Fin 14) : Nat :=
  let x := 14*a.val+b.val
  let y := 14*c.val+d.val
  let z := 100*min x y+max x y
  if z=13 then 360813722081378 else
  if z=35 then 330388945508450 else
  if z=106 then 337830382264517 else
  if z=133 then 23725256942688 else
  if z=633 then 758985678133345 else
  if z=1227 then 759192650815585 else
  if z=1244 then 23724738877536 else
  if z=1335 then 769626102601825 else
  if z=1422 then 760042847330689 else
  if z=1441 then 23751026746752 else
  if z=2134 then 23518800255072 else
  if z=2145 then 752602023499873 else
  if z=2241 then 760032862181473 else
  if z=2744 then 23724770334816 else
  if z=3445 then 759624093702241 else
  if z=4243 then 23724737892480 else
  if z=4250 then 23724737913984 else
  if z=4350 then 759191613247585 else
  0
private theorem outside_ok : External 208917638747463284592505671734315825095379149092185195191369858 r outer := by decide +kernel
private theorem inside_ok : Internal 208917638747463284592505671734315825095379149092185195191369858 2305843009214218240 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 208917638747463284592505671734315825095379149092185195191369858 2305843009214218240 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
end X2_1

theorem refute2 {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 208917638747463284592505671734315825095379149092185195191369858 0 := by
  refine branch 1 4 (by decide) (by decide) (X2_0.deny board) ?_
  exact X2_1.deny board

#print axioms refute2
end Erdos556External.C10FivePlan

namespace Erdos556External.C10FivePlan
open C10FiveTrace C10FiveCount C10FiveProof
open SimpleGraph
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 24000


namespace X3_0
private def r (i : Fin 4) : Fin 14 := ⟨(401440 >>> (5*i.val) &&& 31)%14,by omega⟩
private def outer (a b : Fin 4) : Nat :=
  let z := 4*a.val+b.val
  if z=1 then 23724737892672 else
  if z=2 then 24469568349504 else
  if z=3 then 1518493061388386 else
  if z=6 then 23724738521184 else
  if z=7 then 1518689244816581 else
  if z=11 then 24469863438432 else
  0
private def code (a : Fin 4) (b : Fin 14) : Nat :=
  29558526272343668532857088258753034602811256340852325067896493414333016496449698258863698797362667104514793817578720103205655610355515283975711715994209993968981662133286106075453926284774022973026991074754486685302248784345246994852915597665185627970735961538452142572559624631885852034778118099230250735351783430145009131219709363495916310840937419197799943164370868102981135673229509575494461825603728639689448726134301365392934943799499662475294723578714637664998902266300311467357082876026964519719909240144836367727485318764984492954144112615129008287787027224943241342802503098743275658709809263619581265643646600573235696685221975100137269211399767423084699092244198876381050214687437117650352010759999840314686789990495096178460072297037631950054359171556775986147121503649836200258880147745960854299853604430756428392496238725616178333914416144320010490873832304516383293993611101633408196956590841557486579948088966407384328886655000338864287655662979472697462732035872562498730095128271286294107247930701419274256565423921866190025683874785062289422 >>> (64*(14*a.val+b.val)) &&& 18446744073709551615
private def block (a : Fin 4) (b : Fin 14) (c : Fin 4) (d : Fin 14) : Nat :=
  let x := 14*a.val+b.val
  let y := 14*c.val+d.val
  let z := 100*min x y+max x y
  if z=526 then 24468535947744 else
  if z=528 then 548321464643330 else
  if z=643 then 782993150328385 else
  if z=644 then 24468639858240 else
  if z=650 then 24469243838016 else
  if z=818 then 23724731606784 else
  if z=927 then 976688970931298 else
  if z=935 then 977107723524194 else
  if z=945 then 759191644994401 else
  if z=1933 then 783026187156577 else
  if z=1940 then 24469243837536 else
  if z=1946 then 542233140667589 else
  if z=2034 then 783026187159649 else
  if z=2041 then 24455858866272 else
  if z=2628 then 146498733352706 else
  if z=2735 then 23944411389024 else
  if z=2745 then 23724738911328 else
  if z=3340 then 783016003934305 else
  if z=3346 then 783003131615329 else
  if z=3441 then 782597244622945 else
  if z=3545 then 766221163468897 else
  if z=4046 then 759192537569377 else
  if z=4344 then 23724737925216 else
  if z=4350 then 23724738515040 else
  if z=4450 then 759191632484449 else
  0
private theorem outside_ok : External 212131514835981265143589601568206991181514189094725737804628098 r outer := by decide +kernel
private theorem inside_ok : Internal 212131514835981265143589601568206991181514189094725737804628098 0 14 r code block := by
  intro a
  fin_cases a <;> decide +kernel
theorem deny {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 212131514835981265143589601568206991181514189094725737804628098 0 :=
  score board (by have:=board.margin;omega)
    r outer outside_ok code block inside_ok
end X3_0

theorem refute3 {V : Type} [Fintype V] {δ : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ) : Deny G v 212131514835981265143589601568206991181514189094725737804628098 0 := by
  exact X3_0.deny board

#print axioms refute3
end Erdos556External.C10FivePlan

namespace Erdos556External.C10FivePhysical
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C10FiveTrace C10FiveCount C10FiveProof
set_option autoImplicit false
set_option maxHeartbeats 2200000

def Forward (t a b : Nat) : Prop :=
  (a+1=b ∧ b<8) ∨ (a+1=b ∧ 8≤a) ∨ (a=t ∧ b=8) ∨ (a=t+4 ∧ b=13) ∨ (a=0 ∧ b=7)
instance (t a b : Nat) : Decidable (Forward t a b) := by unfold Forward;infer_instance

def Cover (t m : Nat) : Prop :=
  ∀ i j : Fin 14,arc m i.val j.val=true → Forward t i.val j.val ∨ Forward t j.val i.val
instance (t m : Nat) : Decidable (Cover t m) := by unfold Cover;infer_instance

theorem close {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 8) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P 2) (i j : Fin 8) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 5)) (P.vertex j))
    (noCycle : ¬(labelled G).HasCycleLength 10) (link : G.Adj (P.vertex 0) (P.vertex (Fin.last 7)))
    (margin : Fintype.card V+1≤4*δ)
    (m : Nat) (legal : Cover i.val m)
    (refute : ∀ v : Nat→V,Board G v δ→Deny G v m 0) : False := by
  let v (t : Nat) := if h:t<8 then P.vertex ⟨t,h⟩ else Q.vertex ⟨(t-8)%6,by omega⟩
  have onP (a : Fin 8) : v a.val=P.vertex a := by
    unfold v
    rw [dite_eq_left a.isLt]
  have onQ (a : Fin 6) : v (8+a.val)=Q.vertex a := by
    unfold v
    rw [dite_eq_right (show ¬8+a.val<8 by omega)]
    exact congrArg Q.vertex (Fin.ext (by have:=a.isLt;dsimp;omega))
  have before (a : Nat) (ha : a<8) : v a=P.vertex ⟨a,ha⟩ := onP ⟨a,ha⟩
  have after (a : Nat) (lo : 8≤a) (hi : a<14) : v a=Q.vertex ⟨a-8,by omega⟩ := by
    have h := onQ ⟨a-8,by omega⟩
    change v (8+(a-8))=_ at h
    rwa [show 8+(a-8)=a by omega] at h
  have inj (a b : Nat) (sa : a<14) (sb : b<14) (eq : v a=v b) : a=b := by
    by_cases ea : a<8
    · rw [before _ ea] at eq
      by_cases eb : b<8
      · rw [before _ eb] at eq
        exact congrArg Fin.val (P.injective eq)
      rw [after b (by omega) sb] at eq
      exact (apart _ _ eq).elim
    rw [after a (by omega) sa] at eq
    by_cases eb : b<8
    · rw [before _ eb] at eq
      exact (apart _ _ eq.symm).elim
    rw [after b (by omega) sb] at eq
    have diff : a-8=b-8 := congrArg Fin.val (Q.injective eq)
    omega
  have board : Board G v δ := by
    refine ⟨minimum,inj,?_,margin⟩
    intro w cap mask code start finish distinct sound cert
    exact C10FiveTrace.contradiction P absent noCycle (start.trans (onP 0)) (finish.trans (onP 7))
      distinct sound cert
  have forward {n : Nat} (R : Path G.Adj (n+1)) (a b : Fin (n+1)) (next : a.val+1=b.val) :
      G.Adj (R.vertex a) (R.vertex b) := by
    let t : Fin n := ⟨a.val,by omega⟩
    have f : a=t.castSucc := Fin.ext rfl
    have g : b=t.succ := Fin.ext next.symm
    rw [f,g];exact R.step t
  have first (a b : Nat) (sa : a<14) (sb : b<14) (valid : Forward i.val a b) :
      G.Adj (v a) (v b) := by
    rcases valid with ⟨next,lt⟩|⟨next,lo⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [before a (by omega),before _ lt]
      exact forward P _ _ next
    · rw [after a lo sa,after b (by omega) sb]
      exact forward Q _ _ (by dsimp;omega)
    · rw [onP i]
      exact enter
    · rw [gap,onP j]
      exact leave.symm
    exact link
  have sound : Sound G v 14 m := by
    intro a b sa sb edge
    rcases legal ⟨a,sa⟩ ⟨b,sb⟩ edge with hit|hit
    · exact first _ _ sa sb hit
    exact (first _ _ sb sa hit).symm
  exact refute v board sound (fun _ _ _ _ hit=>by simp [arc] at hit)

#print axioms close
end Erdos556External.C10FivePhysical

namespace Erdos556External.C10Five
open GraphBicycles ActualOddBase SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C10FivePlan C10FivePhysical
set_option autoImplicit false
set_option maxHeartbeats 2800000
theorem impossible {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 8) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ExtendsBy P 2) (i j : Fin 8) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 5)) (P.vertex j))
    (absent : ¬(labelled G).HasCycleLength 10) (link : G.Adj (P.vertex 0) (P.vertex (Fin.last 7)))
    (margin : Fintype.card V+1≤4*δ) : False := by
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
  rcases cases with h|h|h|h
  · exact close G minimum P Q apart noGrowth i j gap enter leave absent link margin
      206507231681074799179192724608109952632055844787843315884261762 (by rw [h];decide +kernel) (fun _ b=>refute0 b)
  · exact close G minimum P Q apart noGrowth i j gap enter leave absent link margin
      207310700703204294316963706983508530027708384276921102024999042 (by rw [h];decide +kernel) (fun _ b=>refute1 b)
  · exact close G minimum P Q apart noGrowth i j gap enter leave absent link margin
      208917638747463284592505671734315825095379149092185195191369858 (by rw [h];decide +kernel) (fun _ b=>refute2 b)
  · exact close G minimum P Q apart noGrowth i j gap enter leave absent link margin
      212131514835981265143589601568206991181514189094725737804628098 (by rw [h];decide +kernel) (fun _ b=>refute3 b)

#print axioms impossible
end Erdos556External.C10Five
