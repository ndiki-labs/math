module
import all C12ShortCircumference
import all Erdos556.Statement
import Mathlib.Data.Fintype.EquivFin

/-! Christian Hissibini, private. Cycle splice rules in the short-rim
case of Rosta, section 2. The two cuts use two distinct exterior vertices.
Finite index checks cover both short odd rims and the rim of length ten. -/
namespace Erdos556External.C12RostaSpokes

open RamseyC12
set_option autoImplicit false

def EdgePattern (s : Nat) := Fin s → Fin s → Bool

def CheckedTour {s l : Nat} (required : EdgePattern s) (order : Fin l → Fin s) : Prop :=
  Function.Injective order ∧ ∀ i,required (order i) (order (Erdos556.next i))=true

theorem lift {s l n : Nat} (G : Graph n) (labels : Fin s ↪ Fin n) (required : EdgePattern s)
    (real : ∀ a b,required a b=true → G.adj (labels a) (labels b)=true)
    (order : Fin l→Fin s) (tour : CheckedTour required order) :
    Erdos556External.ExteriorBlockReduction.ContainsExact (C12ShortCircumference.relation G) l := by
  exact ⟨labels ∘ order,labels.injective.comp tour.1,fun i=>real _ _ (tour.2 i)⟩

def undirected (s : Nat) (a b : Nat) (u v : Fin s) : Bool :=
  decide ((u.val=a ∧ v.val=b) ∨ (u.val=b ∧ v.val=a))

def rim (k s : Nat) (u v : Fin s) : Bool :=
  decide (u.val<k ∧ v.val<k ∧
    ((u.val+1)%k=v.val ∨ (v.val+1)%k=u.val))

def one (k : Nat) (u v : Fin (k+1)) : Bool :=
  rim k (k+1) u v || undirected (k+1) 0 k u v || undirected (k+1) 1 k u v

def oneOrder (k : Nat) (i : Fin (k+1)) : Fin (k+1) :=
  if i.val=k then ⟨0,Nat.zero_lt_succ k⟩ else
    if i.val=0 then ⟨k,Nat.lt_succ_self k⟩ else i

def two (k d : Nat) (u v : Fin (k+2)) : Bool :=
  rim k (k+2) u v ||
    (undirected (k+2) 0 k u v || undirected (k+2) d k u v) ||
    (undirected (k+2) 1 (k+1) u v || undirected (k+2) (d+1) (k+1) u v)

def twoOrder (k d : Nat) (i : Fin (k+2)) : Fin (k+2) :=
  let word := [0,k] ++ (List.range d).reverse.map (·+1) ++ [k+1] ++
    (List.range (k-d-1)).map (fun j=>d+1+j)
  ⟨word[i.val]?.getD 0 % (k+2), Nat.mod_lt _ (by omega)⟩

instance checkedTourDecidable {s l : Nat} (required : EdgePattern s) (order : Fin l→Fin s) :
    Decidable (CheckedTour required order) := by
  unfold CheckedTour Function.Injective
  infer_instance

theorem one_checked (k : Nat) (short : k=9 ∨ k=10 ∨ k=11) :
    CheckedTour (one k) (oneOrder k) := by
  rcases short with rfl | rfl | rfl <;> unfold CheckedTour Function.Injective <;> decide +kernel

theorem two_checked (k : Nat) (short : k=9 ∨ k=10 ∨ k=11)
    (d : Fin k) (second : 2 ≤ d.val) (space : d.val+1 < k) :
    CheckedTour (two k d.val) (twoOrder k d.val) := by
  have nine : ∀ q : Fin 9, 2 ≤ q.val → q.val+1 < 9 →
      CheckedTour (two 9 q.val) (twoOrder 9 q.val) := by unfold CheckedTour Function.Injective;decide +kernel
  have ten : ∀ q : Fin 10, 2 ≤ q.val → q.val+1 < 10 →
      CheckedTour (two 10 q.val) (twoOrder 10 q.val) := by unfold CheckedTour Function.Injective;decide +kernel
  have eleven : ∀ q : Fin 11, 2 ≤ q.val → q.val+1 < 11 →
      CheckedTour (two 11 q.val) (twoOrder 11 q.val) := by unfold CheckedTour Function.Injective;decide +kernel
  rcases short with rfl | rfl | rfl
  · exact nine d second space
  · exact ten d second space
  exact eleven d second space

theorem grows_one {n k : Nat} (G : Graph n) (short : k=9 ∨ k=10 ∨ k=11)
    (labels : Fin (k+1) ↪ Fin n)
    (implemented : ∀ a b,one k a b=true → G.adj (labels a) (labels b)=true) :
    Erdos556External.ExteriorBlockReduction.ContainsExact (C12ShortCircumference.relation G) (k+1) :=
  lift G labels _ implemented _ (one_checked k short)

theorem grows_two {n k : Nat} (G : Graph n) (short : k=9 ∨ k=10 ∨ k=11)
    (d : Fin k) (second : 2 ≤ d.val) (space : d.val+1 < k)
    (labels : Fin (k+2) ↪ Fin n)
    (implemented : ∀ a b,two k d.val a b=true → G.adj (labels a) (labels b)=true) :
    Erdos556External.ExteriorBlockReduction.ContainsExact (C12ShortCircumference.relation G) (k+2) :=
  lift G labels _ implemented _ (two_checked k short d second space)

#print axioms grows_one
#print axioms grows_two

end Erdos556External.C12RostaSpokes
