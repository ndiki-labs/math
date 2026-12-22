module
import all C17ThetaKernel
namespace Erdos556External.C17ThetaProof
open SimpleGraph C17ThetaTrace C17ThetaCount
set_option autoImplicit false
set_option maxHeartbeats 2000000
def InternalSet {p q k : Nat} (m cap ban : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin (p+q+3),
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin (p+q+3),code h l=c →
        (i=h ∧ j=l) ∨ valid p q (put M (r h).val l.val) (p+q+3) (block i j h l)=true
    else a=j ∨ arc ban a.val j.val=true ∨ valid p q M (p+q+3) (c-cap)=true

instance {p q k : Nat} (m cap ban : Nat) (r : Rows p q k) (code : Fin k→Fin (p+q+3)→Nat)
    (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat) : Decidable (InternalSet (p:=p) (q:=q) m cap ban r code block) := by
  unfold InternalSet
  infer_instance

theorem scoreSet {V : Type} [Fintype V] {p q δ k m cap ban : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v p q δ)
    (cost : cap+Fintype.card V<k*δ+(p+q+3))
    (r : Rows p q k) (outer : Fin k→Fin k→Nat) (cert : External (p:=p) (q:=q) m r outer)
    (code : Fin k→Fin (p+q+3)→Nat) (block : Fin k→Fin (p+q+3)→Fin k→Fin (p+q+3)→Nat)
    (table : InternalSet (p:=p) (q:=q) m cap ban r code block)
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
end Erdos556External.C17ThetaProof
