module
import all C10SixProof
namespace Erdos556External.C10SixPhysical
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open ActualOddBase
open C12SixTrace (arc Sound)
open C10SixTrace C10SixCount C10SixProof
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u

def Forward (p t a b : Nat) : Prop :=
  (a+1=b ∧ b≤p) ∨ (a+1=b ∧ p<a) ∨ (a=t ∧ b=p+1) ∨ (a=t+4 ∧ b=p+7) ∨ (a=0 ∧ b=p)
instance (p t a b : Nat) : Decidable (Forward p t a b) := by unfold Forward;infer_instance

def Cover (p t m : Nat) : Prop :=
  ∀ i j : Fin (p+8),arc m i.val j.val=true → Forward p t i.val j.val ∨ Forward p t j.val i.val
instance (p t m : Nat) : Decidable (Cover p t m) := by unfold Cover;infer_instance

theorem close {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (closed : G.Adj (P.vertex 0) (P.vertex (Fin.last p))) (cycleFree : ¬(labelled G).HasCycleLength 10)
    (absent : ¬ExtendsBy P (9-p)) (i j : Fin (p+1)) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 6)) (P.vertex j))
    (roof : p≤7) (stock : 6≤δ) (ord : Fintype.card V≤3*δ+9) (margin : Fintype.card V+1≤4*δ)
    (missing : Missing P Q)
    (m : Nat) (legal : Cover p i.val m)
    (refute : ∀ v : Nat→V,Board G v δ p→Deny G v p m 0) : False := by
  let v (t : Nat) := if h:t<p+1 then P.vertex ⟨t,h⟩ else Q.vertex ⟨(t-(p+1))%7,by omega⟩
  have onP (a : Fin (p+1)) : v a.val=P.vertex a := by
    unfold v
    rw [dite_eq_left a.isLt]
  have onQ (a : Fin 7) : v (p+1+a.val)=Q.vertex a := by
    unfold v
    rw [dite_eq_right (show ¬p+1+a.val<p+1 by omega)]
    exact congrArg Q.vertex (Fin.ext (by have:=a.isLt;dsimp;omega))
  have before (a : Nat) (ha : a<p+1) : v a=P.vertex ⟨a,ha⟩ := onP ⟨a,ha⟩
  have after (a : Nat) (lo : p+1≤a) (hi : a<p+8) : v a=Q.vertex ⟨a-(p+1),by omega⟩ := by
    have h := onQ ⟨a-(p+1),by omega⟩
    change v (p+1+(a-(p+1)))=_ at h
    rwa [show p+1+(a-(p+1))=a by omega] at h
  have inj (a b : Nat) (sa : a<p+8) (sb : b<p+8) (eq : v a=v b) : a=b := by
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
  have board : Board G v δ p := by
    refine ⟨minimum,inj,?_,roof,stock,ord,margin⟩
    intro w cap mask code inside agree distinct sound cert
    exact C10SixTrace.impossible P Q cycleFree absent missing inside
      (fun a=>(agree a.val (by have:=a.isLt;omega)).trans (onP a))
      (fun b=>(agree (p+1+b.val) (by have:=b.isLt;omega)).trans (onQ b)) distinct sound cert
  have first (a b : Nat) (sa : a<p+8) (sb : b<p+8) (valid : Forward p i.val a b) :
      G.Adj (v a) (v b) := by
    rcases valid with ⟨next,lt⟩|⟨next,lo⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,equal⟩
    · rw [before a (by omega),before b (by omega)]
      exact C16Rows.forward P _ _ next
    · rw [after a lo sa,after b (by omega) sb]
      exact C16Rows.forward Q _ _ (by dsimp;omega)
    · rw [onP i,show v (p+1)=Q.vertex 0 from onQ 0]
      exact enter
    · rw [gap,onP j,show v (p+7)=Q.vertex (Fin.last 6) from onQ (Fin.last 6)]
      exact leave.symm
    rw [equal,show v 0=P.vertex 0 from onP 0,show v p=P.vertex (Fin.last p) from onP (Fin.last p)]
    exact closed
  have sound : Sound G v (p+8) m := by
    intro a b sa sb edge
    rcases legal ⟨a,sa⟩ ⟨b,sb⟩ edge with hit|hit
    · exact first _ _ sa sb hit
    exact (first _ _ sb sa hit).symm
  exact refute v board sound (fun _ _ _ _ hit=>by simp [arc] at hit)

#print axioms close
end Erdos556External.C10SixPhysical
