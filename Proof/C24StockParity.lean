module
import all C24StockLocal

namespace Erdos556External.C24StockParity
open SimpleGraph Erdos556.OddWindows TwoPathExtension
open ShortExteriorSplice (ExtendsBy)
set_option autoImplicit false
universe u

def evenInner (x : Fin 16) : Prop := x.val%2=0 ∧ x.val≠0
def oddInner (x : Fin 16) : Prop := x.val%2=1 ∧ x.val≠1 ∧ x.val≠15
instance (x : Fin 16) : Decidable (evenInner x) := by unfold evenInner; infer_instance
instance (x : Fin 16) : Decidable (oddInner x) := by unfold oddInner; infer_instance

private theorem odd_swap {a b : Fin 16} (ha : oddInner a) (hb : oddInner b) :
    (∀ z,¬oddInner z → Equiv.swap a b z=z) ∧
      (∀ z,oddInner z → oddInner (Equiv.swap a b z)) := by
  constructor
  · intro z hz
    exact Equiv.swap_apply_of_ne_of_ne (fun eq=>hz (eq.symm ▸ ha)) (fun eq=>hz (eq.symm ▸ hb))
  intro z hz
  by_cases za : z=a
  · subst z
    simpa using hb
  by_cases zb : z=b
  · subst z
    simpa using ha
  rwa [Equiv.swap_apply_of_ne_of_ne za zb]

private theorem move_two {a b c d : Fin 16} (ha : oddInner a) (hb : oddInner b)
    (hc : oddInner c) (hd : oddInner d) (ab : a≠b) (cd : c≠d) :
    ∃ e : Equiv.Perm (Fin 16),e a=c ∧ e b=d ∧ (∀ z,¬oddInner z → e z=z) := by
  classical
  let e₁ := Equiv.swap a c
  have first : e₁ a=c := Equiv.swap_apply_left a c
  have secondIn : oddInner (e₁ b) := (odd_swap ha hc).2 b hb
  let e₂ := Equiv.swap (e₁ b) d
  have stays : e₂ c=c :=
    Equiv.swap_apply_of_ne_of_ne (fun h=>ab (e₁.injective (first.trans h))) cd
  refine ⟨e₁.trans e₂,?_,?_,?_⟩
  · change e₂ (e₁ a)=c
    rw [first,stays]
  · exact Equiv.swap_apply_left (e₁ b) d
  intro z hz
  change e₂ (e₁ z)=z
  rw [(odd_swap ha hc).1 z hz,(odd_swap secondIn hd).1 z hz]

private def template (mode : Fin 3) (i : Fin 16) : Fin 16 :=
  let order : List Nat := if mode.val=0 then [0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15]
    else if mode.val=1 then [0,1,3,2,4,5,6,7,8,9,10,11,12,13,14,15]
    else [0,1,2,4,3,6,5,8,7,10,9,12,11,14,13,15]
  ⟨order[i.val]?.getD 0 % 16,Nat.mod_lt _ (by decide)⟩

private def specialA (mode : Fin 3) : Fin 16 := if mode.val=0 then 3 else if mode.val=1 then 1 else 13
private def specialB (mode : Fin 3) : Fin 16 := if mode.val=0 then 5 else if mode.val=1 then 3 else 15

private theorem instructions :
    ∀ mode : Fin 3,
      Function.Injective (template mode) ∧ template mode 0=0 ∧ template mode 15=15 ∧
        (∃ j : Fin 15,template mode j.castSucc=2 ∧ template mode j.succ=4) ∧
        (∀ j : Fin 15,
          (template mode j.castSucc=0 ∧ template mode j.succ=1) ∨
          evenInner (template mode j.castSucc) ∨ evenInner (template mode j.succ) ∨
            (template mode j.castSucc=specialA mode ∧ template mode j.succ=specialB mode)) := by
  unfold Function.Injective
  decide +kernel

private theorem relabelled {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 16)
    (even : ∀ i : Fin 16,evenInner i → ∀ j, i≠j → G.Adj (P.vertex i) (P.vertex j))
    (absent : ¬ExtendsBy P 8) (x : Outside P)
    (left : G.Adj (P.vertex 2) x.val) (right : G.Adj x.val (P.vertex 4))
    (mode : Fin 3) (e : Equiv.Perm (Fin 16)) (fixed : ∀ z,¬oddInner z → e z=z)
    (edge : G.Adj (P.vertex (e (specialA mode))) (P.vertex (e (specialB mode)))) : False := by
  obtain ⟨inj,start,finish,whereEven,valid⟩ := instructions mode
  have fix0 := fixed 0 (by decide)
  have fix1 := fixed 1 (by decide)
  have fix2 := fixed 2 (by decide)
  have fix4 := fixed 4 (by decide)
  have fixLast := fixed 15 (by decide)
  let Q : Path G.Adj 16 := {
    vertex := fun j=>P.vertex (e (template mode j))
    injective := P.injective.comp (e.injective.comp inj)
    step := by
      intro j
      have different : e (template mode j.castSucc)≠e (template mode j.succ) := by
        intro eq
        have h := congrArg Fin.val (inj (e.injective eq))
        change j.val=j.val+1 at h
        omega
      rcases valid j with ⟨a,b⟩|L|R|⟨a,b⟩
      · change G.Adj (P.vertex (e (template mode j.castSucc))) (P.vertex (e (template mode j.succ)))
        rw [a,b,fix0,fix1]
        exact P.step 0
      · have stays := fixed (template mode j.castSucc) (fun h=>by
          have l := L.1
          have k := h.1
          omega)
        have mapped : evenInner (e (template mode j.castSucc)) := by rwa [stays]
        exact even _ mapped _ different
      · have stays := fixed (template mode j.succ) (fun h=>by
          have l := R.1
          have k := h.1
          omega)
        have mapped : evenInner (e (template mode j.succ)) := by rwa [stays]
        exact (even _ mapped _ different.symm).symm
      change G.Adj (P.vertex (e (template mode j.castSucc))) (P.vertex (e (template mode j.succ)))
      rwa [a,b]
  }
  obtain ⟨j,hj,hk⟩ := whereEven
  have enters : G.Adj x.val (Q.vertex j.castSucc) := by
    change G.Adj x.val (P.vertex (e (template mode j.castSucc)))
    rw [hj,fix2]
    exact left.symm
  have leaves : G.Adj x.val (Q.vertex j.succ) := by
    change G.Adj x.val (P.vertex (e (template mode j.succ)))
    rwa [hk,fix4]
  obtain ⟨d,lo,hi,R,beginning,ending⟩ := CommonNeighborExtension.consecutive
    (fun _ _ adj=>adj.symm) Q x.val (fun a=>x.property (e (template mode a)))
    j.castSucc j.succ rfl enters leaves
  have first : Q.vertex 0=P.vertex 0 := by change P.vertex (e (template mode 0))=_; rw [start,fix0]
  have last : Q.vertex (Fin.last 15)=P.vertex (Fin.last 15) := by
    change P.vertex (e (template mode 15))=P.vertex 15
    rw [finish,fixLast]
  exact absent ⟨d,lo,by omega,R,beginning.trans first,ending.trans last⟩

theorem odd_independent {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 16)
    (even : ∀ i : Fin 16,evenInner i → ∀ j,i≠j → G.Adj (P.vertex i) (P.vertex j))
    (absent : ¬ExtendsBy P 8) (x : Outside P)
    (left : G.Adj (P.vertex 2) x.val) (right : G.Adj x.val (P.vertex 4))
    (a b : Fin 16) (ha : oddInner a) (hb : b.val%2=1) :
    ¬G.Adj (P.vertex a) (P.vertex b) := by
  classical
  intro edge
  by_cases atFirst : b=1
  · subst b
    let e := Equiv.swap (3:Fin 16) a
    have fixed := (odd_swap (by decide : oddInner 3) ha).1
    apply relabelled G P even absent x left right 1 e fixed
    change G.Adj (P.vertex (e 1)) (P.vertex (e 3))
    rw [fixed _ (by decide),Equiv.swap_apply_left]
    exact edge.symm
  by_cases atLast : b=15
  · subst b
    let e := Equiv.swap (13:Fin 16) a
    have fixed := (odd_swap (by decide : oddInner 13) ha).1
    apply relabelled G P even absent x left right 2 e fixed
    change G.Adj (P.vertex (e 13)) (P.vertex (e 15))
    rwa [show e 15=15 from fixed 15 (by decide),show e 13=a from Equiv.swap_apply_left 13 a]
  have hb' : oddInner b := ⟨hb,fun h=>atFirst (Fin.ext h),fun h=>atLast (Fin.ext h)⟩
  obtain ⟨e,fromA,toB,fixed⟩ := move_two (by decide : oddInner 3) (by decide : oddInner 5)
    ha hb' (by decide) (fun h=>G.irrefl (by simpa only [h] using edge))
  apply relabelled G P even absent x left right 0 e fixed
  change G.Adj (P.vertex (e 3)) (P.vertex (e 5))
  rwa [fromA,toB]


private theorem mixed_contacts {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 16)
    (even : ∀ i : Fin 16,evenInner i → ∀ j,i≠j → G.Adj (P.vertex i) (P.vertex j))
    (absent : ¬ExtendsBy P 8) (x y : Outside P)
    (left : G.Adj (P.vertex 2) x.val) (right : G.Adj x.val (P.vertex 4))
    {a b : Fin 16} (ha : oddInner a) (hb : oddInner b) (different : a≠b)
    (touchA : G.Adj (P.vertex a) y.val) (touchB : G.Adj y.val (P.vertex b)) : False := by
  obtain ⟨e,fromA,toB,fixed⟩ := move_two (by decide : oddInner 3) (by decide : oddInner 5)
    ha hb (by decide) different
  have notOdd (j : Fin 16) (h : evenInner j) : ¬oddInner j := fun n=>by
    have a := h.1
    have b := n.1
    omega
  have fix0 := fixed 0 (by decide)
  have fix1 := fixed 1 (by decide)
  have fix2 := fixed 2 (by decide)
  have fix4 := fixed 4 (by decide)
  have fixLast := fixed 15 (by decide)
  let Q : Path G.Adj 16 := {
    vertex := P.vertex ∘ e
    injective := P.injective.comp e.injective
    step := by
      intro j
      change G.Adj (P.vertex (e j.castSucc)) (P.vertex (e j.succ))
      have different : e j.castSucc≠e j.succ := by
        intro eq
        have eq' := congrArg Fin.val (e.injective eq)
        change j.val=j.val+1 at eq'
        omega
      by_cases first : j.val=0
      · have exactJ : j=0 := Fin.ext first
        subst j
        change G.Adj (P.vertex (e 0)) (P.vertex (e 1))
        rw [fix0,fix1]
        exact P.step 0
      by_cases parity : j.val%2=0
      · have h : evenInner j.castSucc := ⟨parity,first⟩
        have stays := fixed j.castSucc (notOdd _ h)
        have mapped : evenInner (e j.castSucc) := by rwa [stays]
        exact even _ mapped _ different
      have h : evenInner j.succ := by
        unfold evenInner
        change (j.val+1)%2=0 ∧ j.val+1≠0
        omega
      have stays := fixed j.succ (notOdd _ h)
      have mapped : evenInner (e j.succ) := by rwa [stays]
      exact (even _ mapped _ different.symm).symm
  }
  let xQ : Outside Q := ⟨x.val,fun j=>x.property (e j)⟩
  let yQ : Outside Q := ⟨y.val,fun j=>y.property (e j)⟩
  have enter : G.Adj (Q.vertex 2) xQ.val := by change G.Adj (P.vertex (e 2)) x.val; rwa [fix2]
  have leave : G.Adj xQ.val (Q.vertex 4) := by change G.Adj x.val (P.vertex (e 4)); rwa [fix4]
  have enterY : G.Adj (Q.vertex 3) yQ.val := by change G.Adj (P.vertex (e 3)) y.val; rwa [fromA]
  have leaveY : G.Adj yQ.val (Q.vertex 5) := by change G.Adj y.val (P.vertex (e 5)); rwa [toB]
  obtain ⟨d,positive,bounded,R,start,finish⟩ := C24StockLocal.both_fans (i:=2) G Q
    (by decide) xQ yQ enter leave enterY leaveY
  have first : Q.vertex 0=P.vertex 0 := congrArg P.vertex fix0
  have last : Q.vertex (Fin.last 15)=P.vertex (Fin.last 15) := congrArg P.vertex fixLast
  exact absent ⟨d,positive,bounded,R,start.trans first,finish.trans last⟩

theorem independent_class_impossible {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 16) (minimum : ∀ v,17 ≤ degree G.Adj v)
    (room : Nat.card (Outside P) < 54)
    (even : ∀ i : Fin 16,evenInner i → ∀ j,i≠j → G.Adj (P.vertex i) (P.vertex j))
    (absent : ¬ExtendsBy P 8) (x : Outside P)
    (left : G.Adj (P.vertex 2) x.val) (right : G.Adj x.val (P.vertex 4)) : False := by
  classical
  let point (j : Fin 6) : Fin 16 := ⟨2*j.val+3,by have h:=j.isLt;omega⟩
  have internal (j : Fin 6) : oddInner (point j) := by
    unfold oddInner
    change (2*j.val+3)%2=1 ∧ 2*j.val+3≠1 ∧ 2*j.val+3≠15
    have h := j.isLt
    omega
  have one : Function.Injective point := by
    intro a b eq
    have h := congrArg Fin.val eq
    change 2*a.val+3=2*b.val+3 at h
    exact Fin.ext (by omega)
  let Adj (j : Fin 6) (v : Outside P) := G.Adj (P.vertex (point j)) v.val
  have enough (j : Fin 6) : 9 ≤ Fintype.card {v : Outside P // Adj j v} := by
    let send (a : {i : Fin 16 // G.Adj (P.vertex (point j)) (P.vertex i)}) : Fin 8 :=
      ⟨a.val.val/2,by have h := a.val.isLt;omega⟩
    have evenHits (a : {i : Fin 16 // G.Adj (P.vertex (point j)) (P.vertex i)}) :
        a.val.val%2=0 := by
      by_contra h
      have odd : a.val.val%2=1 := by omega
      exact odd_independent G P even absent x left right (point j) a.val (internal j) odd a.property
    have inj : Function.Injective send := by
      intro a b eq
      have split := congrArg Fin.val eq
      change a.val.val/2=b.val.val/2 at split
      have left := evenHits a
      have right := evenHits b
      exact Subtype.ext (Fin.ext (by omega))
    have contacts := Fintype.card_le_of_injective send inj
    rw [Fintype.card_fin] at contacts
    change PathDoubleSweep.contacts P (P.vertex (point j)) ≤ 8 at contacts
    have floor := minimum (P.vertex (point j))
    have split := degree_split P (P.vertex (point j))
    change 9 ≤ outsideContacts P (P.vertex (point j))
    omega
  let forget (a : Σ j : Fin 6,{v : Outside P // Adj j v}) : Outside P := a.2.val
  have inj : Function.Injective forget := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    by_cases h : i=j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext eq)
    have oneY : G.Adj (P.vertex (point i)) a.val.val := a.property
    have valueEq : a.val.val=b.val.val := congrArg Subtype.val (show a.val=b.val from eq)
    have twoY : G.Adj a.val.val (P.vertex (point j)) := by rw [valueEq]; exact b.property.symm
    exact (mixed_contacts G P even absent x a.val left right (internal i) (internal j)
      (fun e=>h (one e)) oneY twoY).elim
  have bound := Fintype.card_le_of_injective forget inj
  rw [Fintype.card_sigma] at bound
  have paid := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6))) (fun j _=>enough j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at paid
  rw [Nat.card_eq_fintype_card] at room
  omega

#print axioms odd_independent
#print axioms independent_class_impossible
end Erdos556External.C24StockParity
