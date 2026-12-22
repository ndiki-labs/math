module
import all C16Rows
namespace Erdos556External.C12SixTrace
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 1700000
universe u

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

def valid (m cap code : Nat) : Bool :=
  let d := 10 + code%2
  let c := code/2
  (digit c 0==0) && (digit c d==9) && trace m cap c d 0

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

def Sound {V : Type u} (G : SimpleGraph V) (v : Nat→V) (cap m : Nat) : Prop :=
  ∀ i j,i<cap→j<cap→arc m i j=true→G.Adj (v i) (v j)

theorem add {V : Type u} {G : SimpleGraph V} {v : Nat→V} {cap m a b : Nat}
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

theorem contradiction {V : Type u} {G : SimpleGraph V} {v : Nat→V} {cap m code : Nat}
    (P : Path G.Adj 10) (absent : ¬ShortExteriorSplice.ExtendsBy P 2)
    (first : v 0=P.vertex 0) (last : v 9=P.vertex 9)
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j)
    (sound : Sound G v cap m) (legal : valid m cap code=true) : False := by
  let n := 10+code%2
  let c := code/2
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at legal
  obtain ⟨⟨l,r⟩,checked⟩ := legal
  obtain ⟨low,diff,edges⟩ := trace_sound checked
  let tag (i : Fin (9+(1+code%2)+1)) := digit c i.val
  have small (i : Fin (9+(1+code%2)+1)) : tag i<cap := (low i.val (by have:=i.isLt;omega)).1
  have unique : Function.Injective (fun i=>v (tag i)) := by
    intro i j eq
    have same := inj _ _ (small i) (small j) eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (diff _ _ h (by have:=j.isLt;omega) same).elim
    · exact h
    exact (diff _ _ h (by have:=i.isLt;omega) same.symm).elim
  let R : Path G.Adj (9+(1+code%2)+1) :=
    ⟨fun i=>v (tag i),unique,fun i=>sound _ _ (small i.castSucc) (small i.succ)
      (edges i.val (by have:=i.isLt;omega))⟩
  apply absent
  refine ⟨1+code%2,by omega,by omega,R,?_,?_⟩
  · change v (digit c 0)=P.vertex 0
    rw [show digit c 0=0 from l]
    exact first
  change v (digit c (9+(1+code%2)))=P.vertex 9
  rw [show 9+(1+code%2)=10+code%2 by omega,show digit c (10+code%2)=9 from r]
  exact last

#print axioms contradiction
end Erdos556External.C12SixTrace
