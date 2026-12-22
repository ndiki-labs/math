module
import all Odd34TriangleOrder10

namespace Erdos556External.Odd34TriangleCertificates10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

def Edge (n : Nat) := Fin n→Fin n→Bool

inductive Certificate (q n : Nat) where
  | detour1 (route : Fin (q+2)→Fin n)
  | detour2 (route : Fin (q+3)→Fin n)
  | triangle (i j k : Fin n)
  | loop (i : Fin n)
  | failure

def augment {n : Nat} (E : Edge n) (i j : Fin n) : Edge n := fun a b=>
  E a b || decide ((a=i ∧ b=j) ∨ (a=j ∧ b=i))

private def checkRoute {q n d : Nat} (E : Edge (q+1+n)) (route : Fin (d+1)→Fin (q+1+n)) : Bool :=
  ((List.finRange (d+1)).all fun i=>(List.finRange (d+1)).all fun j=>decide (route i=route j→i=j)) &&
  decide (route 0=0 ∧ route (Fin.last d)=Fin.castAdd n (Fin.last q)) &&
  (List.finRange d).all (fun i=>E (route i.castSucc) (route i.succ))

def check {q n : Nat} (E : Edge (q+1+n)) :
    Certificate q (q+1+n)→Bool
  | .detour1 route => checkRoute E route
  | .detour2 route => checkRoute E route
  | .triangle i j k => E i j && E i k && E j k
  | .loop i => E i i
  | .failure => false

private theorem decodeRoute {q n d : Nat} (E : Edge (q+1+n)) (route : Fin (d+1)→Fin (q+1+n))
    (valid : checkRoute E route=true) :
    Function.Injective route ∧ (route 0=Fin.castAdd n 0 ∧ route (Fin.last d)=Fin.castAdd n (Fin.last q)) ∧
      ∀ i : Fin d,E (route i.castSucc) (route i.succ)=true := by
  have double := Bool.and_eq_true_iff.mp valid
  have first := Bool.and_eq_true_iff.mp double.1
  have ends : route 0=0 ∧ route (Fin.last d)=Fin.castAdd n (Fin.last q) := of_decide_eq_true first.2
  have zeroEq : (0 : Fin (q+1+n))=Fin.castAdd n 0 := Fin.ext rfl
  refine ⟨?_,⟨ends.1.trans zeroEq,ends.2⟩,?_⟩
  · intro i j eq
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp first.1 i (List.mem_finRange _))
      j (List.mem_finRange _)) : route i=route j→i=j) eq
  exact fun i=>List.all_eq_true.mp double.2 i (List.mem_finRange _)

theorem realize {V : Type u} {p q k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (extra : Fin k→Exterior P Q apart) (injective : Function.Injective extra)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (noDetour : ¬OutsideExtension P Q) (cert : Certificate q (q+1+k))
    (E : Edge (q+1+k))
    (realEdges : ∀ i j,E i j=true→G.Adj (Odd34TriangleOrder10.labelled P Q apart extra i).val (Odd34TriangleOrder10.labelled P Q apart extra j).val)
    (checked : check E cert=true) : False := by
  cases cert with
  | detour1 route =>
      obtain ⟨once,ends,steps⟩ := decodeRoute E route checked
      exact noDetour (Odd34TriangleOrder10.realize P Q apart extra injective
        (d:=1) (by decide) (by decide) route once ends.1 ends.2 (fun i=>realEdges _ _ (steps i)))
  | detour2 route =>
      obtain ⟨once,ends,steps⟩ := decodeRoute E route checked
      exact noDetour (Odd34TriangleOrder10.realize P Q apart extra injective
        (d:=2) (by decide) (by decide) route once ends.1 ends.2 (fun i=>realEdges _ _ (steps i)))
  | triangle i j k =>
      have decoded := Bool.and_eq_true_iff.mp checked
      have edges := Bool.and_eq_true_iff.mp decoded.1
      exact free _ _ _ (realEdges _ _ edges.1) (realEdges _ _ edges.2) (realEdges _ _ decoded.2)
  | loop i => exact G.irrefl (realEdges _ _ checked)
  | failure => cases checked

end Erdos556External.Odd34TriangleCertificates10
