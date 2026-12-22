module
import all C10SixCount
namespace Erdos556External.C10SixProof
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C12SixTrace (arc pair Sound add)
open C10SixCount C10SixTrace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

abbrev Position (p k : Nat) := Fin k × Fin (p+8)
abbrev Rows (p k : Nat) := Fin k→Fin (p+8)

def put (m i j : Nat) : Nat := m ||| pair i j

def External {k : Nat} (p m : Nat) (r : Rows p k) (data : Fin k→Fin k→Nat) : Prop :=
  (∀ a : Fin (p+9),arc m a.val (p+8)=false ∧ arc m (p+8) a.val=false) ∧
  ∀ i j : Fin k,i<j→valid p (put (put m (r i).val (p+8)) (r j).val (p+8)) (p+9) (data i j)=true

instance {k : Nat} (p m : Nat) (r : Rows p k) (data : Fin k→Fin k→Nat) :
    Decidable (External p m r data) := by unfold External;infer_instance

def Internal {k : Nat} (p m f cap : Nat) (r : Rows p k) (code : Fin k→Fin (p+8)→Nat)
    (block : Fin k→Fin (p+8)→Fin k→Fin (p+8)→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin (p+8),
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin (p+8),code h l=c →
        (i=h ∧ j=l) ∨ valid p (put M (r h).val l.val) (p+8) (block i j h l)=true
    else a=j ∨ arc f a.val j.val=true ∨ valid p M (p+8) (c-cap)=true

instance {k : Nat} (p m f cap : Nat) (r : Rows p k) (code : Fin k→Fin (p+8)→Nat)
    (block : Fin k→Fin (p+8)→Fin k→Fin (p+8)→Nat) : Decidable (Internal p m f cap r code block) := by
  unfold Internal
  infer_instance

structure Board {V : Type u} [Fintype V] (G : SimpleGraph V) (v : Nat→V) (δ p : Nat) : Prop where
  minimum : ∀ x,δ≤degree G.Adj x
  inj : ∀ i j,i<(p+8)→j<(p+8)→v i=v j→i=j
  impossible : ∀ {w : Nat→V} {cap m code : Nat},
    p+8≤cap → (∀ i,i<p+8→w i=v i) →
    (∀ i j,i<cap→j<cap→w i=w j→i=j) → Sound G w cap m → valid p m cap code=true → False
  roof : p≤7
  stock : 6≤δ
  small : Fintype.card V≤3*δ+9
  margin : Fintype.card V+1≤4*δ

theorem score {V : Type u} [Fintype V] {p δ k m f cap : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ p)
    (cost : cap+Fintype.card V<k*δ+(p+8))
    (r : Rows p k) (outer : Fin k→Fin k→Nat) (cert : External p m r outer)
    (code : Fin k→Fin (p+8)→Nat) (block : Fin k→Fin (p+8)→Fin k→Fin (p+8)→Nat)
    (table : Internal p m f cap r code block) : Deny G v p m f := by
  intro sound off
  have roof := board.roof
  have hit (i : Fin k) (j : Fin (p+8)) (e : G.Adj (v (r i).val) (v j.val)) :
      Sound G v (p+8) (put m (r i).val j.val) :=
    add sound (by have:=j.isLt;omega) (by have:=(r i).isLt;omega) (by omega) e
  have range (i : Fin k) (j : Fin (p+8)) (e : G.Adj (v (r i).val) (v j.val)) : code i j < cap := by
    by_contra high
    have t := table i j
    dsimp only at t
    rw [ite_eq_right high] at t
    rcases t with same|forbid|kill
    · rw [same] at e
      exact G.irrefl e
    · exact off _ _ (r i).isLt j.isLt forbid e
    exact board.impossible (w:=v) (le_refl _) (fun _ _=>rfl) board.inj (hit _ _ e) kill
  apply total (p:=p) G board.minimum v board.inj r cost code range
  · intro i j a b x y eq
    have t := table i j
    dsimp only at t
    rw [ite_eq_left (range i j x)] at t
    rcases t a b eq.symm with same|kill
    · exact same
    exact (board.impossible (w:=v) (le_refl _) (fun _ _=>rfl) board.inj (add (hit _ _ x) (by have:=b.isLt;omega)
      (by have:=(r a).isLt;omega) (by omega) y) kill).elim
  intro i j lt x far left right
  let w (u : Nat) := if u<(p+8) then v u else x
  have inj : ∀ a b,a<(p+9)→b<(p+9)→w a=w b→a=b := by
    intro a b ha hb eq
    unfold w at eq
    split_ifs at eq with sa sb sb
    · exact board.inj _ _ sa sb eq
    · exact (far ⟨a,sa⟩ eq).elim
    · exact (far ⟨b,sb⟩ eq.symm).elim
    omega
  have lift : Sound G w (p+9) m := by
    intro a b ha hb edge
    have safe : a<(p+8) ∧ b<(p+8) := by
      constructor
      · by_contra no
        rw [show a=(p+8) by omega] at edge
        exact Bool.noConfusion ((cert.1 ⟨b,hb⟩).2.symm.trans edge)
      by_contra no
      rw [show b=(p+8) by omega] at edge
      exact Bool.noConfusion ((cert.1 ⟨a,ha⟩).1.symm.trans edge)
    unfold w
    rw [ite_eq_left safe.1,ite_eq_left safe.2]
    exact sound _ _ safe.1 safe.2 edge
  have known (a : Fin k) (e : G.Adj (v (r a).val) x) : G.Adj (w (r a).val) (w (p+8)) := by
    unfold w
    rw [ite_eq_left (r a).isLt,ite_eq_right (show ¬p+8<p+8 by omega)]
    exact e
  exact board.impossible (w:=w) (by omega) (fun i h=>by unfold w;rw [ite_eq_left h]) inj
    (add (add lift (by omega) (by have:=(r i).isLt;omega) (by omega) (known i left))
      (by omega) (by have:=(r j).isLt;omega) (by omega) (known j right)) (cert.2 i j lt)

#print axioms score
end Erdos556External.C10SixProof
