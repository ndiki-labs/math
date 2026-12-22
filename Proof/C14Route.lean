module
import all C14Center
import all C16Charge

namespace Erdos556External.C14Route
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open C28LongChordRoute (digit)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
universe u

abbrev Link (n : Nat) := Fin n→Fin n→Bool

def visit {n : Nat} (code i : Nat) : Fin (n+1) :=
  ⟨digit code i%(n+1),Nat.mod_lt _ (by omega)⟩

def okay {n : Nat} (known : Link n) (a b : Fin n) (i j : Fin (n+1)) : Prop :=
  if x : i.val<n then
    if y : j.val<n then known ⟨i.val,x⟩ ⟨j.val,y⟩=true
    else i.val=a.val ∨ i.val=b.val
  else j.val<n ∧ (j.val=a.val ∨ j.val=b.val)

instance {n : Nat} (known : Link n) (a b : Fin n) (i j : Fin (n+1)) :
    Decidable (okay known a b i j) := by
  unfold okay
  split <;> try split
  all_goals infer_instance

def Valid {n : Nat} (known : Link n) (a b : Fin n) (code : Nat) : Prop :=
  let d := code%4
  let route := visit (n:=n) (code/4)
  1≤d ∧ d≤2 ∧ (route 0).val=0 ∧ (route (5+d)).val=5 ∧
  Function.Injective (fun i : Fin (5+d+1)=>route i.val) ∧
  ∀ i : Fin (5+d),okay known a b (route i.val) (route (i.val+1))

instance {n : Nat} (known : Link n) (a b : Fin n) (code : Nat) :
    Decidable (Valid known a b code) := by
  unfold Valid Function.Injective
  infer_instance

theorem forbid {V : Type u} {n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (lower : 6≤n)
    (v : Fin n→V) (once : Function.Injective v)
    (base : ∀ (i : Fin n) (j : Fin 6),i.val=j.val→v i=Q.vertex j)
    (out : ∀ i j,P.vertex i≠v j)
    (known : Link n) (sound : ∀ i j,known i j=true→G.Adj (v i) (v j))
    (a b : Fin n) (code : Nat) (cert : Valid known a b code)
    (x : Exterior P Q apart) (fresh : ∀ i,v i≠x.val.val)
    (ax : G.Adj (v a) x.val.val) (bx : G.Adj (v b) x.val.val) : False := by
  let H (i : Fin (n+1)) := if h:i.val<n then v ⟨i.val,h⟩ else x.val.val
  have injective : Function.Injective H := by
    intro i j eq
    unfold H at eq
    split at eq <;> split at eq
    · exact Fin.ext (congrArg (fun y : Fin n=>y.val) (once eq))
    · exact (fresh _ eq).elim
    · exact (fresh _ eq.symm).elim
    exact Fin.ext (by have:=i.isLt;have:=j.isLt;omega)
  have original (i : Fin (n+1)) (j : Fin 6) (eq : i.val=j.val) : H i=Q.vertex j := by
    unfold H
    rw [dite_eq_left (show i.val<n by have:=j.isLt;omega)]
    exact base _ _ eq
  have next (i j : Fin (n+1)) (ok : okay known a b i j) : G.Adj (H i) (H j) := by
    unfold H
    unfold okay at ok
    split at ok
    · rename_i hi
      rw [dite_eq_left hi]
      split at ok
      · rename_i hj
        rw [dite_eq_left hj]
        exact sound _ _ ok
      rename_i hj
      rw [dite_eq_right hj]
      rcases ok with e|e
      · rw [show (⟨i.val,hi⟩ : Fin n)=a from Fin.ext e]
        exact ax
      rw [show (⟨i.val,hi⟩ : Fin n)=b from Fin.ext e]
      exact bx
    rename_i hi
    rw [dite_eq_right hi,dite_eq_left ok.1]
    rcases ok.2 with e|e
    · rw [show (⟨j.val,ok.1⟩ : Fin n)=a from Fin.ext e]
      exact ax.symm
    rw [show (⟨j.val,ok.1⟩ : Fin n)=b from Fin.ext e]
    exact bx.symm
  let d := code%4
  let atRank := visit (n:=n) (code/4)
  obtain ⟨lo,hi,l,r,inj,steps⟩ := cert
  let T : Path G.Adj (5+d+1) :=
    ⟨fun i=>H (atRank i.val),injective.comp inj,fun i=>next _ _ (steps i)⟩
  apply absent
  refine ⟨d,lo,hi,T,original _ _ l,original _ _ r,?_⟩
  intro i j
  change P.vertex i≠H (atRank j.val)
  unfold H
  split
  · exact out _ _
  exact x.val.property i

#print axioms forbid
end Erdos556External.C14Route
