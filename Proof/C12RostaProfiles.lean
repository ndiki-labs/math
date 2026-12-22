module
import all C12SkeletonProfiles
import all Erdos556.Statement

/-! Christian Hissibini, private. Classify only the spoke profiles
relative to a rim of length 9, 10 or 11. All graph recruitment is separate. -/
namespace Erdos556External.C12RostaProfiles

open C12SkeletonProfiles
set_option autoImplicit false
set_option maxRecDepth 32768

def consecutive {k : Nat} (a b : Fin k) : Bool :=
  decide (Erdos556.next a=b ∨ Erdos556.next b=a)

def forward {k : Nat} (A B : Finset (Fin k)) : Prop :=
  compatible (fun i j : Fin k=>decide (Erdos556.next i∈B ∧ Erdos556.next j∈B ∧ i≠j)) A A

theorem forward_iff {k : Nat} (A B : Finset (Fin k)) :
    forward A B ↔ ∀ i∈A,∀ j∈A,Erdos556.next i∈B → Erdos556.next j∈B → i=j := by
  constructor
  · intro f i hi j hj ni nj
    by_contra! unequal
    exact (of_decide_eq_false (f i hi j hj)) ⟨ni,nj,unequal⟩
  intro f i hi j hj
  apply decide_eq_false
  intro h
  exact h.2.2 (f i hi j hj h.1 h.2.1)

def jointly {k : Nat} (A B : Finset (Fin k)) : Prop :=
  forward A B ∧ forward B A

instance {k : Nat} (A B : Finset (Fin k)) : Decidable (jointly A B) := by
  unfold jointly forward
  infer_instance

def low (k : Nat) : List (Finset (Fin k)) :=
  (profiles consecutive).filter (fun A=>decide (k/2 ≤ A.card))

theorem in_low {k : Nat} (A : Finset (Fin k))
    (fit : compatible consecutive A A) (many : k/2 ≤ A.card) :
    A∈low k :=
  List.mem_filter.mpr ⟨correct consecutive A fit,decide_eq_true many⟩

def checkCap (k : Nat) : Bool :=
  checkCard (@consecutive k) (k/2)

theorem cap {k : Nat} (short : k=9 ∨ k=10 ∨ k=11)
    (A : Finset (Fin k)) (fit : compatible consecutive A A) :
    A.card ≤ k/2 := by
  apply card_le _ A fit
  rcases short with rfl | rfl | rfl <;> decide +kernel

def checkCommon (k : Nat) : Bool :=
  (low k).all fun A=>
    (List.finRange k).any fun i=>
      (low k).all fun B=>decide (jointly A B → i∈B)

theorem common {k : Nat} (short : k=9 ∨ k=10 ∨ k=11)
    (A : Finset (Fin k)) (actual : A∈low k) :
    ∃ i : Fin k,∀ B∈low k,jointly A B → i∈B := by
  have checked : checkCommon k=true := by
    rcases short with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨i,_,all⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked A actual)
  exact ⟨i,fun B known=>of_decide_eq_true (List.all_eq_true.mp all B known)⟩

private theorem alternating_table :
    (low 10).all (fun A=> (List.finRange 10).all fun i=>
      decide ((Erdos556.next i∈A ↔ i∉A) ∧
        (Erdos556.next (Erdos556.next i)∈A ↔ i∈A)))=true := by decide +kernel

theorem alternates (A : Finset (Fin 10)) (top : A∈low 10) (i : Fin 10) :
    (Erdos556.next i∈A ↔ i∉A) ∧ (Erdos556.next (Erdos556.next i)∈A ↔ i∈A) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp alternating_table A top) i (List.mem_finRange i))

private theorem equal_table :
    (low 10).all (fun A=>(low 10).all fun B=>decide (jointly A B → A=B))=true := by decide +kernel

theorem same_even (A B : Finset (Fin 10)) (a : A∈low 10) (b : B∈low 10) (joint : jointly A B) :
    A=B :=
  (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp equal_table A a) B b)) joint

#print axioms cap
#print axioms common
#print axioms alternates
#print axioms same_even

end Erdos556External.C12RostaProfiles
