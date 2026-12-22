module
import all C13PathsOnDisjointSets

/-! Bondy and Erdős, Ramsey Numbers for Cycles in Graphs (1973), Theorem 2.
This specialization checks the cycle-position witnesses used in its odd-to-even
step at orders 9, 11, and 13. The colours remain arbitrary. -/
namespace Erdos556External.C7BondyErdosShortening

open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def Mono {n : Nat} (c : Fin n→Fin n→Bool) (l : Nat) (shade : Bool) : Prop :=
  ∃ f : Fin l → Fin n,Function.Injective f ∧ ∀ i,c (f i) (f (cycleStep i 1))=shade

def Symmetric {n : Nat} (c : Fin n→Fin n→Bool) : Prop := ∀ i j,c i j=c j i

private def Pair {k : Nat} (x y a b : Fin k) : Prop := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
private instance {k : Nat} (x y a b : Fin k) : Decidable (Pair x y a b) := by unfold Pair;infer_instance

private def Leg {k : Nat} (S : List Nat) (E : List (Fin k × Fin k)) (x y : Fin k) : Prop :=
  (∃ d∈S,y=cycleStep x d ∨ x=cycleStep y d) ∨
    ∃ e∈E, Pair x y e.1 e.2
private instance {k : Nat} (S : List Nat) (E : List (Fin k × Fin k)) (x y : Fin k) :
    Decidable (Leg S E x y) := by unfold Leg;infer_instance

private def Trace {k l : Nat} (f : Fin l→Fin k) (S : List Nat) (E : List (Fin k × Fin k)) : Prop :=
  Function.Injective f ∧ ∀ i,Leg S E (f i) (f (cycleStep i 1))
private instance {k l : Nat} (f : Fin l→Fin k) (S : List Nat) (E : List (Fin k × Fin k)) :
    Decidable (Trace f S E) := by unfold Trace Function.Injective;infer_instance

private def Steps {k : Nat} (c : Fin k→Fin k→Bool) (shade : Bool) (S : List Nat) : Prop :=
  ∀ d∈S,∀ i,c i (cycleStep i d)=shade

private theorem realize {k l : Nat} {c : Fin k→Fin k→Bool} (symm : Symmetric c)
    {f : Fin l→Fin k} {shade : Bool} {S : List Nat} {E : List (Fin k × Fin k)}
    (trace : Trace f S E) (steps : Steps c shade S) (add : ∀ e∈E,c e.1 e.2=shade) :
    Mono c l shade := by
  refine ⟨f,trace.1,?_⟩
  intro i
  rcases trace.2 i with step|chord
  · obtain ⟨d,hd,e|e⟩ := step
    · rw [e]
      exact steps d hd _
    rw [symm,e]
    exact steps d hd _
  obtain ⟨⟨a,b⟩,here,h|h⟩ := chord
  · rw [h.1,h.2]
    exact add _ here
  rw [symm,h.1,h.2]
  exact add _ here

private theorem only_other {b c : Bool} (hne : b≠c) : b=(!c) := by
  cases c <;> cases b <;> simp_all

private theorem force {k l : Nat} {c : Fin k→Fin k→Bool} (symm : Symmetric c)
    {shade : Bool} {S : List Nat} {x y : Fin k} {f : Fin l→Fin k}
    (trace : Trace f S [(x,y)]) (steps : Steps c shade S) (avoid : ¬Mono c l shade) :
    c x y=(!shade) := by
  apply only_other
  intro same
  apply avoid (realize symm trace steps ?_)
  rintro e he
  obtain rfl := List.mem_singleton.mp he
  exact same

private def shift {k l : Nat} (a : Fin k) (f : Fin l→Fin k) : Fin l→Fin k :=
  fun i=>cycleStep a (f i).val

abbrev order (m : Fin 3) := 2*m.val+8+1

private def oddLayout (m : Fin 3) (row : List Nat) (i : Fin (order m-1)) : Fin (order m) :=
  cycleStep 0 (row.getD i.val 0)

private def omitTwo (m : Fin 3) : Fin (order m-1) → Fin (order m) :=
  oddLayout m (match m with
    | 0 => [0,2,3,4,5,6,7,8]
    | 1 => [0,2,3,4,5,6,7,8,9,10]
    | _ => [0,2,3,4,5,6,7,8,9,10,11,12])

private def omitFour (m : Fin 3) : Fin (order m-1) → Fin (order m) :=
  oddLayout m (match m with
    | 0 => [0,4,6,8,1,3,5,7]
    | 1 => [0,4,6,8,10,1,3,5,7,9]
    | _ => [0,4,6,8,10,12,1,3,5,7,9,11])

private def omitThree (m : Fin 3) : Fin (order m-1) → Fin (order m) :=
  oddLayout m (match m with
    | 0 => [0,1,2,3,7,6,5,4]
    | 1 => [0,1,2,3,4,5,9,10,6,7]
    | _ => [0,1,2,3,4,5,6,7,11,12,8,9])

private def finish (m : Fin 3) : Fin (order m-1) → Fin (order m) :=
  oddLayout m (match m with
    | 0 => [0,2,4,1,3,5,8,6]
    | 1 => [0,2,4,1,3,5,7,9,6,8]
    | _ => [0,2,4,1,3,5,7,9,12,10,8,11])

private theorem verifiedTwo (m : Fin 3) : ∀ i : Fin (order m),
    Trace (shift i (omitTwo m)) [1] [(i,cycleStep i 2)] := by
  fin_cases m <;> decide +kernel

private theorem verifiedFour (m : Fin 3) : ∀ i : Fin (order m),
    Trace (shift i (omitFour m)) [2] [(i,cycleStep i 4)] := by
  fin_cases m <;> decide +kernel

private theorem verifiedThree (m : Fin 3) : ∀ i : Fin (order m),
    Trace (shift i (omitThree m)) [1,4] [(i,cycleStep i 3)] := by
  fin_cases m <;> decide +kernel

private theorem verifiedFinish (m : Fin 3) : Trace (finish m) [2,3] [] := by
  fin_cases m <;> decide +kernel

theorem odd_step (m : Fin 3) (c : Fin (order m)→Fin (order m)→Bool) (shade : Bool)
    (symm : Symmetric c) (cycle : ∀ i,c i (cycleStep i 1)=shade) : ∃ j,Mono c (order m-1) j := by
  by_contra! avoid
  have open₁ : Steps c shade [1] := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact cycle
  have two (i : Fin (order m)) : c i (cycleStep i 2)=(!shade) :=
    force symm (verifiedTwo m i) open₁ (avoid shade)
  have open₂ : Steps c (!shade) [2] := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact two
  have four (i : Fin (order m)) : c i (cycleStep i 4)=shade := by
    simpa only [Bool.not_not] using force symm (verifiedFour m i) open₂ (avoid (!shade))
  have open₄ : Steps c shade [1,4] := by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl
    · exact cycle
    exact four
  have three (i : Fin (order m)) : c i (cycleStep i 3)=(!shade) :=
    force symm (verifiedThree m i) open₄ (avoid shade)
  have open₃ : Steps c (!shade) [2,3] := by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl
    · exact two
    exact three
  exact avoid (!shade) (realize symm (verifiedFinish m) open₃ (by simp))

abbrev evenOrder (m : Fin 3) := 2*m.val+7+1

private def layout (m : Fin 3) (row : List Nat) (i : Fin (evenOrder m-1)) : Fin (evenOrder m) :=
  cycleStep 0 (row.getD i.val 0)

private def evenTwo (m : Fin 3) := match m with
  | 0 => [0,2,3,4,5,6,7]
  | 1 => [0,2,3,4,5,6,7,8,9]
  | _ => [0,2,3,4,5,6,7,8,9,10,11]

private theorem evenTwo_valid (m : Fin 3) : ∀ i : Fin (evenOrder m),
    Trace (shift i (layout m (evenTwo m))) [1] [(i,cycleStep i 2)] := by
  fin_cases m <;> decide +kernel

private def EvenChord (m : Fin 3) (d : Fin 2) : Prop := d=0 ∨ m=2
private instance (m : Fin 3) (d : Fin 2) : Decidable (EvenChord m d) := by unfold EvenChord;infer_instance

private def gap (d : Fin 2) : Nat := 4+2*d.val

private def nearEdge (m : Fin 3) (d : Fin 2) (i : Fin (evenOrder m)) :
    Fin (evenOrder m) × Fin (evenOrder m) :=
  (cycleStep i (evenOrder m-1),cycleStep i (gap d-2))

private def farEdge (m : Fin 3) (d : Fin 2) (i : Fin (evenOrder m)) :
    Fin (evenOrder m) × Fin (evenOrder m) :=
  (cycleStep i 1,cycleStep i (gap d+2))

private def nearRows (m : Fin 3) (d : Fin 2) : List Nat :=
  if d=1 then [0,1,2,3,4,11,10,9,8,7,6]
  else match m with
    | 0 => [0,1,2,7,6,5,4]
    | 1 => [0,1,2,9,8,7,6,5,4]
    | _ => [0,1,2,11,10,9,8,7,6,5,4]

private def farRows (m : Fin 3) (d : Fin 2) : List Nat :=
  if d=1 then [0,6,5,4,3,2,1,8,9,10,11]
  else match m with
    | 0 => [0,4,3,2,1,6,7]
    | 1 => [0,4,3,2,1,6,7,8,9]
    | _ => [0,4,3,2,1,6,7,8,9,10,11]

private def leaveRows (m : Fin 3) (d : Fin 2) : List Nat :=
  if d=1 then [0,2,4,11,9,7,5,3,1,8,10]
  else match m with
    | 0 => [0,2,7,5,3,1,6]
    | 1 => [0,2,9,7,5,3,1,6,8]
    | _ => [0,2,11,9,7,5,3,1,6,8,10]

private theorem near_valid (m : Fin 3) (d : Fin 2) : ∀ i : Fin (evenOrder m),EvenChord m d →
    Trace (shift i (layout m (nearRows m d))) [1] [(i,cycleStep i (gap d)),nearEdge m d i] := by
  fin_cases m <;> fin_cases d <;> decide +kernel

private theorem far_valid (m : Fin 3) (d : Fin 2) : ∀ i : Fin (evenOrder m),EvenChord m d →
    Trace (shift i (layout m (farRows m d))) [1] [(i,cycleStep i (gap d)),farEdge m d i] := by
  fin_cases m <;> fin_cases d <;> decide +kernel

private theorem leave_valid (m : Fin 3) (d : Fin 2) : ∀ i : Fin (evenOrder m),EvenChord m d →
    Trace (shift i (layout m (leaveRows m d))) [2] [nearEdge m d i,farEdge m d i] := by
  fin_cases m <;> fin_cases d <;> decide +kernel

theorem even_classes (m : Fin 3) (c : Fin (evenOrder m)→Fin (evenOrder m)→Bool)
    (shade : Bool) (symm : Symmetric c) (cycle : ∀ i,c i (cycleStep i 1)=shade)
    (avoid : ∀ j,¬Mono c (evenOrder m-1) j) :
    ∀ x y,x≠y→x.val%2=y.val%2→c x y=(!shade) := by
  have one : Steps c shade [1] := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact cycle
  have two (i : Fin (evenOrder m)) : c i (cycleStep i 2)=(!shade) :=
    force symm (evenTwo_valid m i) one (avoid shade)
  have byTwo : Steps c (!shade) [2] := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact two
  have long (d : Fin 2) (kind : EvenChord m d) (i : Fin (evenOrder m)) :
      c i (cycleStep i (gap d))=(!shade) := by
    apply only_other
    intro wrong
    have mark {f : Fin (evenOrder m-1)→Fin (evenOrder m)}
        {edge : Fin (evenOrder m) × Fin (evenOrder m)}
        (trace : Trace f [1] [(i,cycleStep i (gap d)),edge]) :
        c edge.1 edge.2=(!shade) := by
      apply only_other
      intro bad
      apply avoid shade (realize symm trace one ?_)
      intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl
      · exact wrong
      exact bad
    have a := mark (near_valid m d i kind)
    have b := mark (far_valid m d i kind)
    apply avoid (!shade) (realize symm (leave_valid m d i kind) byTwo ?_)
    intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl
    · exact a
    exact b
  have positions (m : Fin 3) : ∀ x y : Fin (evenOrder m),x≠y→x.val%2=y.val%2 →
      (y=cycleStep x 2 ∨ x=cycleStep y 2) ∨
      ∃ d : Fin 2,EvenChord m d ∧ (y=cycleStep x (gap d) ∨ x=cycleStep y (gap d)) := by
    fin_cases m <;> decide +kernel
  intro x y ne same
  rcases positions m x y ne same with a|⟨d,kind,b⟩
  · rcases a with h|h
    · rw [h]
      exact two x
    rw [symm,h]
    exact two y
  rcases b with h|h
  · rw [h]
    exact long d kind x
  rw [symm,h]
  exact long d kind y

#print axioms odd_step
#print axioms even_classes
end Erdos556External.C7BondyErdosShortening
