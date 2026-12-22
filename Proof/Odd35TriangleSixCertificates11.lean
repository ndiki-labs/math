module
import all Odd35TriangleOrder11

namespace Erdos556External.Odd35TriangleSixCertificates11
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

def Edge (n : Nat) := Fin n→Fin n→Bool

inductive Certificate (n : Nat) where
  | detour1 (route : Fin 8→Fin n)
  | detour2 (route : Fin 9→Fin n)
  | triangle (i j k : Fin n)
  | loop (i : Fin n)
  | split (i j k : Fin n) (left right : Certificate n)
  | failure

def augment {n : Nat} (E : Edge n) (i j : Fin n) : Edge n := fun a b=>
  E a b || decide ((a=i ∧ b=j) ∨ (a=j ∧ b=i))

private def checkRoute {n d : Nat} (E : Edge (7+n)) (route : Fin (d+1)→Fin (7+n)) : Bool :=
  ((List.finRange (d+1)).all fun i=>(List.finRange (d+1)).all fun j=>decide (route i=route j→i=j)) &&
  decide (route 0=0 ∧ route (Fin.last d)=6) &&
  (List.finRange d).all (fun i=>E (route i.castSucc) (route i.succ))

def check {n : Nat} (E : Edge (7+n)) (allowed : Fin (7+n)→Fin (7+n)→Fin (7+n)→Bool) :
    Certificate (7+n)→Bool
  | .detour1 route => checkRoute E route
  | .detour2 route => checkRoute E route
  | .triangle i j k => E i j && E i k && E j k
  | .loop i => E i i
  | .split i j k left right =>
      allowed i j k && check (augment E i k) allowed left && check (augment E j k) allowed right
  | .failure => false

private theorem decodeRoute {n d : Nat} (E : Edge (7+n)) (route : Fin (d+1)→Fin (7+n))
    (valid : checkRoute E route=true) :
    Function.Injective route ∧ (route 0=Fin.castAdd n 0 ∧ route (Fin.last d)=Fin.castAdd n 6) ∧
      ∀ i : Fin d,E (route i.castSucc) (route i.succ)=true := by
  have double := Bool.and_eq_true_iff.mp valid
  have first := Bool.and_eq_true_iff.mp double.1
  have ends : route 0=0 ∧ route (Fin.last d)=6 := of_decide_eq_true first.2
  have zeroEq : (0 : Fin (7+n))=Fin.castAdd n 0 := Fin.ext rfl
  have sixEq : (6 : Fin (7+n))=Fin.castAdd n 6 := by
    apply Fin.ext
    change 6%(7+n)=6
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_,⟨ends.1.trans zeroEq,ends.2.trans sixEq⟩,?_⟩
  · intro i j eq
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp first.1 i (List.mem_finRange _))
      j (List.mem_finRange _)) : route i=route j→i=j) eq
  exact fun i=>List.all_eq_true.mp double.2 i (List.mem_finRange _)

theorem realize {V : Type u} {p k : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (extra : Fin k→Exterior P Q apart) (injective : Function.Injective extra)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (noDetour : ¬OutsideExtension P Q) (cert : Certificate (7+k))
    (E : Edge (7+k)) (allowed : Fin (7+k)→Fin (7+k)→Fin (7+k)→Bool)
    (realEdges : ∀ i j,E i j=true→G.Adj (Odd35TriangleOrder11.labelled P Q apart extra i).val (Odd35TriangleOrder11.labelled P Q apart extra j).val)
    (cover : ∀ i j t,allowed i j t=true →
      G.Adj (Odd35TriangleOrder11.labelled P Q apart extra i).val (Odd35TriangleOrder11.labelled P Q apart extra t).val ∨
      G.Adj (Odd35TriangleOrder11.labelled P Q apart extra j).val (Odd35TriangleOrder11.labelled P Q apart extra t).val)
    (checked : check E allowed cert=true) : False := by
  induction cert generalizing E with
  | detour1 route =>
      obtain ⟨once,ends,steps⟩ := decodeRoute E route checked
      exact noDetour (Odd35TriangleOrder11.realize P Q apart extra injective
        (d:=1) (by decide) (by decide) route once ends.1 ends.2 (fun i=>realEdges _ _ (steps i)))
  | detour2 route =>
      obtain ⟨once,ends,steps⟩ := decodeRoute E route checked
      exact noDetour (Odd35TriangleOrder11.realize P Q apart extra injective
        (d:=2) (by decide) (by decide) route once ends.1 ends.2 (fun i=>realEdges _ _ (steps i)))
  | triangle i j k =>
      have decoded := Bool.and_eq_true_iff.mp checked
      have edges := Bool.and_eq_true_iff.mp decoded.1
      exact free _ _ _ (realEdges _ _ edges.1) (realEdges _ _ edges.2) (realEdges _ _ decoded.2)
  | loop i => exact G.irrefl (realEdges _ _ checked)
  | split i j r left right ihLeft ihRight =>
      have decoded := Bool.and_eq_true_iff.mp checked
      have branch := Bool.and_eq_true_iff.mp decoded.1
      have matchesAugmented (i t : Fin (7+k))
          (link : G.Adj (Odd35TriangleOrder11.labelled P Q apart extra i).val (Odd35TriangleOrder11.labelled P Q apart extra t).val) :
          ∀ a b, augment E i t a b=true→G.Adj (Odd35TriangleOrder11.labelled P Q apart extra a).val (Odd35TriangleOrder11.labelled P Q apart extra b).val := by
        intro a b eq
        rcases Bool.or_eq_true_iff.mp eq with old|new
        · exact realEdges a b old
        rcases (of_decide_eq_true new : (a=i ∧ b=t) ∨ (a=t ∧ b=i)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact link
        exact link.symm
      rcases cover i j r branch.1 with first|last
      · exact ihLeft (augment E i r) (matchesAugmented i r first) branch.2
      exact ihRight (augment E j r) (matchesAugmented j r last) decoded.2
  | failure => cases checked

end Erdos556External.Odd35TriangleSixCertificates11
