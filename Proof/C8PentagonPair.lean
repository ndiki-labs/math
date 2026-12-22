module
public meta import Lean.PrivateName
import all C8OrderTwentyOne

/-! Christian Hissibini, private. Two disjoint pentagons in a triangle-free
graph without a C8 send at most four edges across. -/
namespace Erdos556External.C8PentagonPair
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
universe u

structure Pentagon {n : Nat} (G : Graph n) where
  vertex : Fin 5 → Fin n
  once : Function.Injective vertex
  rim : ∀ i,G.Adj (vertex i) (vertex (cycleStep i 1))

def Pentagon.list {n : Nat} {G : Graph n} (P : Pentagon G) : List (Fin n) :=
  (List.finRange 5).map P.vertex

theorem Pentagon.length {n : Nat} {G : Graph n} (P : Pentagon G) : P.list.length=5 := by
  simp [Pentagon.list]

theorem Pentagon.nodup {n : Nat} {G : Graph n} (P : Pentagon G) : P.list.Nodup :=
  List.Nodup.map P.once (List.nodup_finRange _)

abbrev Slot := Fin 5 × Fin 5
private abbrev Vertex := Fin 5 ⊕ Fin 5
private abbrev left := @Sum.inl (Fin 5) (Fin 5)
private abbrev right := @Sum.inr (Fin 5) (Fin 5)

private def adjacent (a b : Fin 5) : Prop :=
  cycleStep a 1=b ∨ cycleStep b 1=a

private instance (a b : Fin 5) : Decidable (adjacent a b) := by unfold adjacent; infer_instance

private def region (a b : Fin 5) : Bool :=
  if a=0 then !decide (adjacent 0 b) else
  if b=0 then !decide (adjacent 0 a) else
  decide (adjacent 0 a ∧ adjacent 0 b)

private def stepBack (a b : Fin 5) : Fin 5 := ⟨(b.val+5-a.val)%5,by omega⟩

private def allowed (l r : Fin 5) (a b : Vertex) : Prop :=
  match a,b with
  | .inl i,.inl j => adjacent i j
  | .inr i,.inr j => adjacent i j
  | .inl i,.inr j | .inr j,.inl i => (i=0 ∧ j=0) ∨ (i=l ∧ j=r)

private instance (l r : Fin 5) (a b : Vertex) : Decidable (allowed l r a b) := by
  cases a <;> cases b <;> unfold allowed <;> infer_instance

private def word3 (a b c : Vertex) (i : Fin 3) : Vertex :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

private def word8 (a b c d e f g h : Vertex) (i : Fin 8) : Vertex :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

private inductive Witness where
  | tri (f : Fin 3 → Vertex) : Witness
  | oct (f : Fin 8 → Vertex) : Witness

private def wordValid {k : Nat} (l r : Fin 5) (f : Fin k → Vertex) : Prop :=
  Function.Injective f ∧ ∀ i,allowed l r (f i) (f (Erdos556.next i))

private instance {k : Nat} (l r : Fin 5) (f : Fin k → Vertex) : Decidable (wordValid l r f) := by
  unfold wordValid Function.Injective
  infer_instance

private def valid (l r : Fin 5) (w : Option Witness) : Prop :=
  match w with
  | .none => False
  | .some (.tri f) => wordValid l r f
  | .some (.oct f) => wordValid l r f

private instance (l r : Fin 5) (w : Option Witness) : Decidable (valid l r w) := by
  rcases w with _|⟨_|_⟩ <;> unfold valid <;> infer_instance

-- BEGIN WITNESSES
private def witness (l r : Fin 5) : Option Witness :=
  match l.val,r.val with
  | 0,1 => some (.tri (word3 (left 0) (right 0) (right 1)))
  | 0,4 => some (.tri (word3 (left 0) (right 0) (right 4)))
  | 1,0 => some (.tri (word3 (left 0) (left 1) (right 0)))
  | 1,2 => some (.oct (word8 (left 0) (left 4) (left 3) (left 2) (left 1) (right 2) (right 1) (right 0)))
  | 1,3 => some (.oct (word8 (left 0) (left 4) (left 3) (left 2) (left 1) (right 3) (right 4) (right 0)))
  | 2,1 => some (.oct (word8 (left 0) (left 1) (left 2) (right 1) (right 2) (right 3) (right 4) (right 0)))
  | 2,2 => some (.oct (word8 (left 0) (left 4) (left 3) (left 2) (right 2) (right 3) (right 4) (right 0)))
  | 2,3 => some (.oct (word8 (left 0) (left 4) (left 3) (left 2) (right 3) (right 2) (right 1) (right 0)))
  | 2,4 => some (.oct (word8 (left 0) (left 1) (left 2) (right 4) (right 3) (right 2) (right 1) (right 0)))
  | 3,1 => some (.oct (word8 (left 0) (left 4) (left 3) (right 1) (right 2) (right 3) (right 4) (right 0)))
  | 3,2 => some (.oct (word8 (left 0) (left 1) (left 2) (left 3) (right 2) (right 3) (right 4) (right 0)))
  | 3,3 => some (.oct (word8 (left 0) (left 1) (left 2) (left 3) (right 3) (right 2) (right 1) (right 0)))
  | 3,4 => some (.oct (word8 (left 0) (left 4) (left 3) (right 4) (right 3) (right 2) (right 1) (right 0)))
  | 4,0 => some (.tri (word3 (left 0) (left 4) (right 0)))
  | 4,2 => some (.oct (word8 (left 0) (left 1) (left 2) (left 3) (left 4) (right 2) (right 1) (right 0)))
  | 4,3 => some (.oct (word8 (left 0) (left 1) (left 2) (left 3) (left 4) (right 3) (right 4) (right 0)))
  | _,_ => none
-- END WITNESSES

private theorem checked : ∀ l r,region l r=false → valid l r (witness l r) := by decide +kernel

private def compatible (a b : Slot) : Bool :=
  region (stepBack a.1 b.1) (stepBack a.2 b.2)

private def rotate (start i : Fin 5) : Fin 5 := cycleStep start i.val

private theorem rotateBase : ∀ start : Fin 5,rotate start 0=start := by decide
private theorem rotateBack : ∀ a b : Fin 5,rotate a (stepBack a b)=b := by decide
private theorem rotateNext : ∀ a b : Fin 5,rotate a (cycleStep b 1)=cycleStep (rotate a b) 1 := by decide

private theorem impossible {n : Nat} (G : Graph n) (P Q : Pentagon G)
    (disjoint : ∀ i j,P.vertex i≠Q.vertex j)
    (noTriangle : ¬ContainsExact G 3) (noOctagon : ¬ContainsExact G 8)
    (a b : Slot) (acrossA : G.Adj (P.vertex a.1) (Q.vertex a.2))
    (acrossB : G.Adj (P.vertex b.1) (Q.vertex b.2)) (conflict : compatible a b=false) : False := by
  let l := stepBack a.1 b.1
  let r := stepBack a.2 b.2
  let label : Vertex → Fin n := Sum.elim (fun i=>P.vertex (rotate a.1 i)) (fun j=>Q.vertex (rotate a.2 j))
  have once : Function.Injective label := by
    intro u v eq
    rcases u with u|u <;> rcases v with v|v
    · exact congrArg Sum.inl (cycleRotation_injective a.1 (P.once eq))
    · exact False.elim (disjoint _ _ eq)
    · exact False.elim (disjoint _ _ eq.symm)
    exact congrArg Sum.inr (cycleRotation_injective a.2 (Q.once eq))
  have on (R : Pentagon G) (c i j : Fin 5) (hit : adjacent i j) :
      G.Adj (R.vertex (rotate c i)) (R.vertex (rotate c j)) := by
    rcases hit with e|e
    · rw [← e,rotateNext]
      exact R.rim _
    rw [← e,rotateNext]
    exact G.symmetric (R.rim _)
  have across (i j : Fin 5) (hit : (i=0 ∧ j=0) ∨ (i=l ∧ j=r)) :
      G.Adj (P.vertex (rotate a.1 i)) (Q.vertex (rotate a.2 j)) := by
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [rotateBase] using acrossA
    simpa only [l,r,rotateBack] using acrossB
  have transport {k : Nat} {f : Fin k → Vertex} (wordOk : wordValid l r f) : ContainsExact G k := by
    refine ⟨label ∘ f,once.comp wordOk.1,?_⟩
    intro i
    have adj := wordOk.2 i
    rcases h₁ : f i with u|u <;> rcases h₂ : f (Erdos556.next i) with v|v <;>
      simp only [Function.comp_apply,h₁,h₂,label,Sum.elim_inl,Sum.elim_inr]
    · rw [h₁,h₂] at adj
      exact on P a.1 u v adj
    · rw [h₁,h₂] at adj
      exact across u v adj
    · rw [h₁,h₂] at adj
      exact G.symmetric (across v u adj)
    rw [h₁,h₂] at adj
    exact on Q a.2 u v adj
  have validWord := checked l r conflict
  rcases eq : witness l r with _|⟨f|f⟩
  · exact (eq ▸ validWord).elim
  · exact noTriangle (transport (eq ▸ validWord))
  exact noOctagon (transport (eq ▸ validWord))

private def slots : List Slot :=
  (List.finRange 5).flatMap (fun i=>(List.finRange 5).map (fun j=>(i,j)))

private theorem slotNodup : slots.Nodup := by decide +kernel

macro "attachmentCertified%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8LongestAttachments h.getId))

private theorem noFive :
    (attachmentCertified% Erdos556External.C8LongestAttachments.possible) compatible 25 slots 5=false := by
  decide +kernel

theorem crossing {n : Nat} (G : Graph n) (P Q : Pentagon G)
    (disjoint : ∀ i j,P.vertex i≠Q.vertex j)
    (noTriangle : ¬ContainsExact G 3) (noOctagon : ¬ContainsExact G 8) :
    (P.list.map (G.degreeIn Q.list)).sum≤4 := by
  classical
  let present (s : Slot) := decide (G.Adj (P.vertex s.1) (Q.vertex s.2))
  have countRows (xs : List (Fin 5)) :
      (xs.flatMap (fun i=>(List.finRange 5).map (fun j=>(i,j)))).countP present=
        (xs.map (fun i=>G.degreeIn Q.list (P.vertex i))).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.countP_append,List.map_cons,List.sum_cons,ih]
      congr 1
  have count : slots.countP present=(P.list.map (G.degreeIn Q.list)).sum := by
    change slots.countP present=((List.finRange 5).map P.vertex |>.map (G.degreeIn Q.list)).sum
    rw [List.map_map]
    exact countRows _
  rw [← count]
  by_contra overflow
  have many : 5≤slots.countP present := by omega
  have yes := (attachmentCertified% Erdos556External.C8LongestAttachments.possible_of_count)
    compatible present 25 slots 5 (by decide) slotNodup many (by
      intro a _ b _ _ aa bb
      by_contra bad
      exact impossible G P Q disjoint noTriangle noOctagon a b (of_decide_eq_true aa)
        (of_decide_eq_true bb) (Bool.eq_false_of_not_eq_true bad))
  rw [noFive] at yes
  contradiction

private theorem triangle {n : Nat} (G : Graph n) {a b c : Fin n}
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : ContainsExact G 3 := by
  let f (i : Fin 3) := match i.val with | 0 => a | 1 => b | _ => c
  have cases : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2 := by decide
  have ab' : a≠b := fun h=>G.loopless b (h ▸ ab)
  have bc' : b≠c := fun h=>G.loopless c (h ▸ bc)
  have ca' : c≠a := fun h=>G.loopless a (h ▸ ca)
  refine ⟨f,?_,?_⟩
  · intro i j eq
    rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;>
      first | rfl
            | exact False.elim (ab' eq)
            | exact False.elim (ab' eq.symm)
            | exact False.elim (bc' eq)
            | exact False.elim (bc' eq.symm)
            | exact False.elim (ca' eq)
            | exact False.elim (ca' eq.symm)
  intro i
  rcases cases i with rfl|rfl|rfl
  · exact ab
  · exact bc
  exact ca

private def nonconsecutive (a b : Fin 5) : Bool := !decide (adjacent a b)

private theorem impossibleThree :
    (attachmentCertified% Erdos556External.C8LongestAttachments.possible)
      nonconsecutive 5 (List.finRange 5) 3=false := by decide +kernel

theorem contacts {n : Nat} (G : Graph n) (P : Pentagon G)
    (noTriangle : ¬ContainsExact G 3) (v : Fin n) : G.degreeIn P.list v≤2 := by
  classical
  let present (i : Fin 5) := decide (G.Adj v (P.vertex i))
  have count : (List.finRange 5).countP present=G.degreeIn P.list v := by
    unfold Graph.degreeIn Pentagon.list
    rw [List.countP_map]
    rfl
  by_contra overflow
  have many : 3≤(List.finRange 5).countP present := by omega
  have yes := (attachmentCertified% Erdos556External.C8LongestAttachments.possible_of_count)
    nonconsecutive present 5 (List.finRange 5) 3 (by decide) (List.nodup_finRange _) many (by
      intro a _ b _ _ paidA paidB
      have aa : G.Adj v (P.vertex a) := of_decide_eq_true paidA
      have bb : G.Adj v (P.vertex b) := of_decide_eq_true paidB
      simp only [nonconsecutive,Bool.not_eq_true',decide_eq_false_iff_not]
      intro near
      rcases near with e|e
      · exact noTriangle (triangle G aa (e ▸ P.rim a) (G.symmetric bb))
      exact noTriangle (triangle G bb (e ▸ P.rim b) (G.symmetric aa)))
  rw [impossibleThree] at yes
  contradiction

theorem inside {n : Nat} (G : Graph n) (P : Pentagon G)
    (noTriangle : ¬ContainsExact G 3) : G.edgeCountIn P.list≤5 := by
  have cap := CutEdgeBudget.row_sum_le P.list (G.degreeIn P.list) 2 (fun x _=>contacts G P noTriangle x)
  have degree := G.degree_sum P.list
  rw [P.length] at cap
  omega

#print axioms crossing
#print axioms contacts
end Erdos556External.C8PentagonPair
