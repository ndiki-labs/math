module
import all Erdos556External.TwoPathReserveReturn

/-! Private #556, Christian Hissibini.
Structural matching return: connect a list of disjoint real edges with
actual fresh witnesses. Every vertex and endpoint is retained explicitly.
No graph enumeration and no assumed path-producing theorem.
-/
namespace Erdos556External.MatchingStitch

open Erdos556 Erdos556Splices

def endpoints (pairs : List (V × V)) : List V := pairs.flatMap (fun p => [p.1,p.2])

def stitch : List (V × V) → List V → List V
  | [],ws => ws
  | p::ps,[] => p.1::p.2::stitch ps []
  | p::ps,w::ws => p.1::p.2::w::stitch ps ws

theorem stitch_perm {V : Type u} (pairs : List (V × V)) (ws : List V) :
    (stitch pairs ws).Perm (endpoints pairs++ws) := by
  induction pairs generalizing ws with
  | nil => simp [stitch,endpoints]
  | cons p ps ih =>
    cases ws with
    | nil => simpa [stitch,endpoints] using (ih []).cons p.2 |>.cons p.1
    | cons w ws =>
      have tail := ((ih ws).cons w).trans (List.perm_middle (a := w) (l₁ := endpoints ps) (l₂ := ws)).symm
      simpa [stitch,endpoints] using tail.cons p.2 |>.cons p.1

theorem endpoints_length {V : Type u} (pairs : List (V × V)) :
    (endpoints pairs).length=2*pairs.length := by
  induction pairs with
  | nil => simp [endpoints]
  | cons p ps ih => simp [endpoints] at *; omega

theorem stitch_first {V : Type u} (p : V × V) (ps : List (V × V)) (ws : List V) :
    (stitch (p::ps) ws).head?=some p.1 := by cases ws <;> rfl

theorem stitch_last {V : Type u} (pairs : List (V × V)) (ws : List V)
    (nonempty : pairs ≠ []) (size : ws.length+1=pairs.length) :
    (stitch pairs ws).getLast?=pairs.getLast?.map Prod.snd := by
  induction pairs generalizing ws with
  | nil => exact False.elim (nonempty rfl)
  | cons p ps ih =>
    cases ps with
    | nil =>
      have empty : ws=[] := List.eq_nil_of_length_eq_zero (by simpa using size)
      subst ws
      rfl
    | cons q qs =>
      cases ws with
      | nil => simp at size
      | cons w ws =>
        have last := ih ws (by simp) (by simpa using size)
        have tailNonempty : stitch (q::qs) ws ≠ [] := by
          intro equal
          have first := stitch_first q qs ws
          simp [equal] at first
        simpa only [stitch,List.getLast?_cons_cons,List.getLast?_cons_of_ne_nil tailNonempty] using last

theorem stitch_chain {V : Type u} (edge : V → V → Prop)
    (pairs : List (V × V)) (ws : List V)
    (nonempty : pairs ≠ []) (size : ws.length+1=pairs.length)
    (edges : ∀ p ∈ pairs,edge p.1 p.2)
    (bridges : ∀ i (hi : i < ws.length),
      edge (pairs[i]'(by omega)).2 ws[i] ∧ edge ws[i] (pairs[i+1]'(by omega)).1) :
    Chain edge (stitch pairs ws) := by
  induction pairs generalizing ws with
  | nil => exact False.elim (nonempty rfl)
  | cons p ps ih =>
    cases ps with
    | nil =>
      have empty : ws=[] := List.eq_nil_of_length_eq_zero (by simpa using size)
      subst ws
      exact .cons (edges p (by simp)) (.single p.2)
    | cons q qs =>
      cases ws with
      | nil => simp at size
      | cons w ws =>
        have tailSize : ws.length+1=(q::qs).length := by simpa using size
        have tail := ih ws (by simp) (by simpa using size)
          (fun r hr => edges r (List.mem_cons_of_mem p hr))
          (by
            intro i hi
            have step := bridges (Nat.succ i) (by simp; omega)
            change edge ((q::qs)[i]'(by omega)).2 ws[i] ∧
              edge ws[i] ((q::qs)[i+1]'(by omega)).1 at step
            exact step)
        have first := bridges 0 (by simp)
        have initial : Chain edge [p.1,p.2,w] :=
          .cons (edges p (by simp)) (.cons first.1 (.single w))
        exact joinChain initial tail rfl (stitch_first q qs ws) first.2

#check stitch_perm
#print axioms stitch_perm
#check endpoints_length
#print axioms endpoints_length
#check stitch_first
#print axioms stitch_first
#check stitch_last
#print axioms stitch_last
#check stitch_chain
#print axioms stitch_chain

end Erdos556External.MatchingStitch
