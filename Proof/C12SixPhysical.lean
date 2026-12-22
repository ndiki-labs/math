module
import all C12SixProof
namespace Erdos556External.C12SixPhysical
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C12SixTrace C12SixCount C12SixProof
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u

def Forward (t a b : Nat) : Prop :=
  (a+1=b ∧ b<10) ∨ (a+1=b ∧ 10≤a) ∨ (a=t ∧ b=10) ∨ (a=t+5 ∧ b=16)
instance (t a b : Nat) : Decidable (Forward t a b) := by unfold Forward;infer_instance

def Cover (t m : Nat) : Prop :=
  ∀ i j : Fin 17,arc m i.val j.val=true → Forward t i.val j.val ∨ Forward t j.val i.val
instance (t m : Nat) : Decidable (Cover t m) := by unfold Cover;infer_instance

theorem close {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 10) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P 2) (i j : Fin 10) (gap : i.val+5=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 6)) (P.vertex j))
    (stock : 8≤δ) (ord : Fintype.card V≤3*δ+9) (margin : Fintype.card V+1≤4*δ)
    (m : Nat) (legal : Cover i.val m)
    (refute : ∀ v : Nat→V,Board G v δ→Deny G v m 0) : False := by
  let v (t : Nat) := if h:t<10 then P.vertex ⟨t,h⟩ else Q.vertex ⟨(t-10)%7,by omega⟩
  have onP (a : Fin 10) : v a.val=P.vertex a := by
    unfold v
    rw [dite_eq_left a.isLt]
  have onQ (a : Fin 7) : v (10+a.val)=Q.vertex a := by
    unfold v
    rw [dite_eq_right (show ¬10+a.val<10 by omega)]
    exact congrArg Q.vertex (Fin.ext (by have:=a.isLt;dsimp;omega))
  have before (a : Nat) (ha : a<10) : v a=P.vertex ⟨a,ha⟩ := onP ⟨a,ha⟩
  have after (a : Nat) (lo : 10≤a) (hi : a<17) : v a=Q.vertex ⟨a-10,by omega⟩ := by
    have h := onQ ⟨a-10,by omega⟩
    change v (10+(a-10))=_ at h
    rwa [show 10+(a-10)=a by omega] at h
  have inj (a b : Nat) (sa : a<17) (sb : b<17) (eq : v a=v b) : a=b := by
    by_cases ea : a<10
    · rw [before _ ea] at eq
      by_cases eb : b<10
      · rw [before _ eb] at eq
        exact congrArg Fin.val (P.injective eq)
      rw [after b (by omega) sb] at eq
      exact (apart _ _ eq).elim
    rw [after a (by omega) sa] at eq
    by_cases eb : b<10
    · rw [before _ eb] at eq
      exact (apart _ _ eq.symm).elim
    rw [after b (by omega) sb] at eq
    have diff : a-10=b-10 := congrArg Fin.val (Q.injective eq)
    omega
  have board : Board G v δ := by
    refine ⟨minimum,inj,?_,stock,ord,margin⟩
    intro w cap mask code start finish distinct sound cert
    exact C12SixTrace.contradiction P absent (start.trans (onP 0)) (finish.trans (onP 9))
      distinct sound cert
  have first (a b : Nat) (sa : a<17) (sb : b<17) (valid : Forward i.val a b) :
      G.Adj (v a) (v b) := by
    rcases valid with ⟨next,lt⟩|⟨next,lo⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [before a (by omega),before _ lt]
      exact C16Rows.forward P _ _ next
    · rw [after a lo sa,after b (by omega) sb]
      exact C16Rows.forward Q _ _ (by dsimp;omega)
    · rw [onP i]
      exact enter
    rw [gap,onP j]
    exact leave.symm
  have sound : Sound G v 17 m := by
    intro a b sa sb edge
    rcases legal ⟨a,sa⟩ ⟨b,sb⟩ edge with hit|hit
    · exact first _ _ sa sb hit
    exact (first _ _ sb sa hit).symm
  exact refute v board sound (fun _ _ _ _ hit=>by simp [arc] at hit)

#print axioms close
end Erdos556External.C12SixPhysical
