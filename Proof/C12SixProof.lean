module
import all C12SixCount
namespace Erdos556External.C12SixProof
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C12SixTrace C12SixCount
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

abbrev Position (k : Nat) := Fin k × Fin 17
abbrev Rows (k : Nat) := Fin k→Fin 17

def put (m i j : Nat) : Nat := m ||| pair i j

def External {k : Nat} (m : Nat) (r : Rows k) (data : Fin k→Fin k→Nat) : Prop :=
  (∀ a : Fin 18,arc m a.val 17=false ∧ arc m 17 a.val=false) ∧
  ∀ i j : Fin k,i<j→valid (put (put m (r i).val 17) (r j).val 17) 18 (data i j)=true

instance {k : Nat} (m : Nat) (r : Rows k) (data : Fin k→Fin k→Nat) :
    Decidable (External m r data) := by unfold External;infer_instance

def Internal {k : Nat} (m f cap : Nat) (r : Rows k) (code : Fin k→Fin 17→Nat)
    (block : Fin k→Fin 17→Fin k→Fin 17→Nat) : Prop :=
  ∀ i : Fin k,∀ j : Fin 17,
    let a := r i
    let M := put m a.val j.val
    let c := code i j
    if c<cap then
      ∀ h : Fin k,∀ l : Fin 17,code h l=c →
        (i=h ∧ j=l) ∨ valid (put M (r h).val l.val) 17 (block i j h l)=true
    else a=j ∨ arc f a.val j.val=true ∨ valid M 17 (c-cap)=true

instance {k : Nat} (m f cap : Nat) (r : Rows k) (code : Fin k→Fin 17→Nat)
    (block : Fin k→Fin 17→Fin k→Fin 17→Nat) : Decidable (Internal m f cap r code block) := by
  unfold Internal
  infer_instance

structure Board {V : Type u} [Fintype V] (G : SimpleGraph V) (v : Nat→V) (δ : Nat) : Prop where
  minimum : ∀ x,δ≤degree G.Adj x
  inj : ∀ i j,i<17→j<17→v i=v j→i=j
  impossible : ∀ {w : Nat→V} {cap m code : Nat},
    w 0=v 0 → w 9=v 9 →
    (∀ i j,i<cap→j<cap→w i=w j→i=j) → Sound G w cap m → valid m cap code=true → False
  stock : 8≤δ
  small : Fintype.card V≤3*δ+9
  margin : Fintype.card V+1≤4*δ

theorem score {V : Type u} [Fintype V] {δ k m f cap : Nat} {G : SimpleGraph V} {v : Nat→V}
    (board : Board G v δ)
    (cost : cap+Fintype.card V<k*δ+17)
    (r : Rows k) (outer : Fin k→Fin k→Nat) (cert : External m r outer)
    (code : Fin k→Fin 17→Nat) (block : Fin k→Fin 17→Fin k→Fin 17→Nat)
    (table : Internal m f cap r code block) : Deny G v m f := by
  intro sound off
  have hit (i : Fin k) (j : Fin 17) (e : G.Adj (v (r i).val) (v j.val)) :
      Sound G v 17 (put m (r i).val j.val) :=
    add sound (by have:=j.isLt;omega) (by have:=(r i).isLt;omega) (by decide) e
  have range (i : Fin k) (j : Fin 17) (e : G.Adj (v (r i).val) (v j.val)) : code i j < cap := by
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
  let w (u : Nat) := if u<17 then v u else x
  have inj : ∀ a b,a<18→b<18→w a=w b→a=b := by
    intro a b ha hb eq
    unfold w at eq
    split_ifs at eq with sa sb sb
    · exact board.inj _ _ sa sb eq
    · exact (far ⟨a,sa⟩ eq).elim
    · exact (far ⟨b,sb⟩ eq.symm).elim
    omega
  have lift : Sound G w 18 m := by
    intro a b ha hb edge
    have safe : a<17 ∧ b<17 := by
      constructor
      · by_contra no
        rw [show a=17 by omega] at edge
        exact Bool.noConfusion ((cert.1 ⟨b,hb⟩).2.symm.trans edge)
      by_contra no
      rw [show b=17 by omega] at edge
      exact Bool.noConfusion ((cert.1 ⟨a,ha⟩).1.symm.trans edge)
    unfold w
    rw [ite_eq_left safe.1,ite_eq_left safe.2]
    exact sound _ _ safe.1 safe.2 edge
  have known (a : Fin k) (e : G.Adj (v (r a).val) x) : G.Adj (w (r a).val) (w 17) := by
    change G.Adj (w (r a).val) x
    unfold w
    rw [ite_eq_left (r a).isLt]
    exact e
  exact board.impossible (w:=w) rfl rfl inj
    (add (add lift (by decide) (by have:=(r i).isLt;omega) (by decide) (known i left))
      (by decide) (by have:=(r j).isLt;omega) (by decide) (known j right)) (cert.2 i j lt)

#print axioms score
end Erdos556External.C12SixProof
