module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd34TriangleOrder10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

def labelled {V : Type u} {p q k : Nat} {edge : V→V→Prop} (P : Path edge (p+1))
    (Q : Path edge (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (extra : Fin k→Exterior P Q apart) (i : Fin (q+1+k)) : Outside P :=
  Fin.addCases (liftOutside P Q apart).vertex (fun j=>(extra j).val) i

theorem injective_label {V : Type u} {p q k : Nat} {edge : V→V→Prop} (P : Path edge (p+1))
    (Q : Path edge (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (extra : Fin k→Exterior P Q apart) (injective : Function.Injective extra) :
    Function.Injective (labelled P Q apart extra) := by
  intro i j
  refine Fin.addCases (m:=q+1) (n:=k) ?_ ?_ i <;> refine Fin.addCases (m:=q+1) (n:=k) ?_ ?_ j
  · intro b a eq
    have body : (liftOutside P Q apart).vertex a=(liftOutside P Q apart).vertex b := by
      simpa only [labelled,Fin.addCases_left] using eq
    exact congrArg (Fin.castAdd k) ((liftOutside P Q apart).injective body)
  · intro b a eq
    have body : (liftOutside P Q apart).vertex a=(extra b).val := by
      simpa only [labelled,Fin.addCases_left,Fin.addCases_right] using eq
    exact False.elim ((extra b).property a body)
  · intro b a eq
    have body : (liftOutside P Q apart).vertex b=(extra a).val := by
      simpa only [labelled,Fin.addCases_left,Fin.addCases_right] using eq.symm
    exact False.elim ((extra a).property b body)
  intro b a eq
  have body : (extra a).val=(extra b).val := by
    simpa only [labelled,Fin.addCases_right] using eq
  exact congrArg (Fin.natAdd (q+1)) (injective (Subtype.ext body))

theorem realize {V : Type u} {p q k d : Nat} {edge : V→V→Prop} (P : Path edge (p+1))
    (Q : Path edge (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (extra : Fin k→Exterior P Q apart) (injective : Function.Injective extra)
    (lo : 1≤d) (hi : d≤2)
    (order : Fin (q+d+1)→Fin (q+1+k)) (once : Function.Injective order)
    (first : order 0=Fin.castAdd k 0) (last : order (Fin.last (q+d))=Fin.castAdd k (Fin.last q))
    (connected : ∀ i : Fin (q+d),
      edge (labelled P Q apart extra (order i.castSucc)).val (labelled P Q apart extra (order i.succ)).val) :
    OutsideExtension P Q := by
  let R : Path edge (q+d+1) :=
    ⟨fun n=>(labelled P Q apart extra (order n)).val,
      fun _ _ eq=>once (injective_label P Q apart extra injective (Subtype.ext eq)),connected⟩
  refine ⟨d,lo,hi,R,?_,?_,fun i j=>(labelled P Q apart extra (order j)).property i⟩
  · change (labelled P Q apart extra (order 0)).val=Q.vertex 0
    rw [first]
    simp [labelled,liftOutside]
  change (labelled P Q apart extra (order (Fin.last (q+d)))).val=Q.vertex (Fin.last q)
  rw [last]
  simp [labelled,liftOutside]

end Erdos556External.Odd34TriangleOrder10
