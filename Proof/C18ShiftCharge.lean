module
import all C28LongChordRoute
import all C32GlobalFanRecruit

namespace Erdos556External.C18ShiftCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C28LongChordRoute
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

abbrev Coordinates (k q : Nat) := Fin k × Fin (q+1)
abbrev Rows (k q : Nat) := Fin k → Fin (q+1)
abbrev Fee (k q : Nat) := Fin k × Fin k → Coordinates k q

def present {k q : Nat} (rows : Rows k q) (f : Coordinates k q) : Chords q :=
  fun a b => decide (a.val+1=b.val ∨ b.val+1=a.val ∨ (a=rows f.1 ∧ b=f.2) ∨ (b=rows f.1 ∧ a=f.2))

def proper {k q : Nat} (rows : Rows k q) (fee : Fee k q)
    (code : Fin k × Fin k → Nat) : Prop :=
  ∀ i j : Fin k,i<j → let f := fee (i,j)
    rows f.1=f.2 ∨ Valid 1 (code (i,j)) (present rows f) (fun _ : Fin 1=>(rows i,rows j))

instance {k q : Nat} (rows : Rows k q) (fee : Fee k q)
    (code : Fin k × Fin k → Nat) : Decidable (proper rows fee code) := by
  unfold proper
  infer_instance

def feasible {k q : Nat} (fee : Fee k q) (allowed : Coordinates k q→Bool) : Prop :=
  (∀ i j : Fin k,i<j → allowed (fee (i,j))=true) ∧
  ∀ i j : Fin k,i<j → ∀ a b : Fin k,a<b → fee (i,j)=fee (a,b) → (i,j)=(a,b)

instance {k q : Nat} (fee : Fee k q) (allowed : Coordinates k q→Bool) :
    Decidable (feasible fee allowed) := by
  unfold feasible
  infer_instance

private theorem step {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (a b : Fin (q+1)) (next : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
  let k : Fin q := ⟨a.val,by have := b.isLt;omega⟩
  have l : k.castSucc=a := Fin.ext rfl
  have r : k.succ=b := Fin.ext next
  have edge := Q.step k
  change G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) at edge
  rwa [l,r] at edge

theorem charge {V : Type u} [Fintype V] {p q k : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (positive : 0<k)
    (rows : Rows k q) (fee : Fee k q) (code : Fin k × Fin k → Nat)
    (allowed : Coordinates k q→Bool) (good : proper rows fee code)
    (cost : feasible fee allowed)
    (admissible : ∀ i j,G.Adj (Q.vertex (rows i)) (Q.vertex j) → allowed (i,j)=true)
    (unique : ∀ (i j : Fin k),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex (rows i)) x.val.val → G.Adj (Q.vertex (rows j)) x.val.val →
      G.Adj (Q.vertex (rows i)) y.val.val → G.Adj (Q.vertex (rows j)) y.val.val → x=y) :
    (∑ i : Fin k,contacts Q (Q.vertex (rows i)))+
      (∑ i : Fin k,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (rows i)) z.val.val}) ≤
      Fintype.card (Exterior P Q apart)+Fintype.card {x : Coordinates k q // allowed x=true} := by
  classical
  let Z := Exterior P Q apart
  let line (i : Fin k) (z : Z) := G.Adj (Q.vertex (rows i)) z.val.val
  let edge (f : Coordinates k q) := G.Adj (Q.vertex (rows f.1)) (Q.vertex f.2)
  let keep (x : Fin k × Fin k) := decide (¬edge (fee x))
  have permitted (i j : Fin k) (lt : i<j) (z : Z) (iz : line i z) (jz : line j z) :
      keep (i,j)=true := by
    apply decide_eq_true
    intro adj
    let f := fee (i,j)
    change G.Adj (Q.vertex (rows f.1)) (Q.vertex f.2) at adj
    have correct (a b : Fin (q+1)) (hit : present rows f a b=true) :
        G.Adj (Q.vertex a) (Q.vertex b) := by
      rcases of_decide_eq_true hit with first|second|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact step G Q a b first
      · exact (step G Q b a second).symm
      · exact adj
      exact adj.symm
    rcases good i j lt with eq|route
    · change rows f.1=f.2 at eq
      rw [eq] at adj
      exact G.irrefl adj
    exact C28LongChordRoute.excludes_attach G P Q apart (present rows f) correct
      (rows i,rows j) route detour z ⟨iz,jz⟩
  have exterior := C32SparseFanScore.score positive line keep permitted unique
  let A := Σ i : Fin k,{j : Fin (q+1) // G.Adj (Q.vertex (rows i)) (Q.vertex j)}
  let B := {x : Fin k × Fin k // x.1<x.2 ∧ keep x=true}
  let D := {x : Coordinates k q // allowed x=true}
  let bill : A ⊕ B → D := fun u=>match u with
    | .inl a=>⟨(a.1,a.2.val),admissible _ _ a.2.property⟩
    | .inr b=>⟨fee b.val,cost.1 _ _ b.property.1⟩
  have distinct (a : A) (b : B) : bill (.inl a) ≠ bill (.inr b) := by
    intro eq
    have project : (a.1,a.2.val)=fee b.val :=
      congrArg (fun t : D=>t.val) eq
    have deny : ¬edge (fee b.val) := of_decide_eq_true b.property.2
    rw [←project] at deny
    exact deny a.2.property
  have inj : Function.Injective bill := by
    intro x y eq
    have proj := congrArg (fun t : D=>t.val) eq
    cases x with
    | inl a =>
      cases y with
      | inl c =>
        obtain ⟨i,j,h⟩ := a
        obtain ⟨r,s,t⟩ := c
        change (i,j)=(r,s) at proj
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj proj
        rfl
      | inr b => exact (distinct a b eq).elim
    | inr b =>
      cases y with
      | inl a => exact (distinct a b eq.symm).elim
      | inr c =>
        exact congrArg Sum.inr (Subtype.ext (cost.2 _ _ b.property.1 _ _ c.property.1 proj))
  have count := Fintype.card_le_of_injective bill inj
  rw [Fintype.card_sum,Fintype.card_sigma] at count
  change (∑ i : Fin k,contacts Q (Q.vertex (rows i)))+Fintype.card B≤Fintype.card D at count
  change (∑ i : Fin k,Fintype.card {z : Exterior P Q apart // G.Adj (Q.vertex (rows i)) z.val.val}) ≤
      Fintype.card (Exterior P Q apart)+Fintype.card B at exterior
  change _≤Fintype.card (Exterior P Q apart)+Fintype.card D
  omega

#print axioms charge
end Erdos556External.C18ShiftCharge
