module
import all C16SparseTally
import all C18ShiftData

namespace Erdos556External.C16Charge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C18ShiftCharge (Coordinates Fee)
open C16SparseTally (pair)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe u

def Payable {k q : Nat} (rel : Fin k × Fin k→Bool)
    (fee : Fee k q) (allowed : Coordinates k q→Bool) : Prop :=
  (∀ i j : Fin k,i<j → rel (i,j)=true → allowed (fee (i,j))=true) ∧
  ∀ i j : Fin k,i<j → rel (i,j)=true → ∀ a b : Fin k,a<b → rel (a,b)=true →
    fee (i,j)=fee (a,b) → (i,j)=(a,b)

instance {k q : Nat} (rel : Fin k × Fin k→Bool) (fee : Fee k q) (allowed : Coordinates k q→Bool) :
    Decidable (Payable rel fee allowed) := by
  unfold Payable
  infer_instance

open scoped Classical

theorem bill {V : Type u} [Fintype V] {p q k δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (W : Fin k → V) (outside : ∀ i j,P.vertex j≠W i)
    (active : Exterior P Q apart → Prop)
    (rel : Fin k × Fin k → Bool) (fee : Fee k q) (allowed : Coordinates k q→Bool)
    (cost : Payable rel fee allowed)
    (admissible : ∀ i j,G.Adj (W i) (Q.vertex j) → allowed (i,j)=true)
    (used : ∀ i (z : Exterior P Q apart),G.Adj (W i) z.val.val → active z)
    (ready : ∀ z : Exterior P Q apart, ∃ a : Fin k,∀ i,G.Adj (W i) z.val.val →
      G.Adj (W a) z.val.val ∧ (a < i → rel (a,i)=true) ∧ (i<a → rel (i,a)=true))
    (charged : ∀ i j : Fin k,i<j → rel (i,j)=true → ∀ z : Exterior P Q apart,
      G.Adj (W i) z.val.val → G.Adj (W j) z.val.val →
      ¬G.Adj (W (fee (i,j)).1) (Q.vertex (fee (i,j)).2))
    (unique : ∀ (i j : Fin k),i<j → rel (i,j)=true → ∀ (x y : Exterior P Q apart),
      G.Adj (W i) x.val.val → G.Adj (W j) x.val.val →
      G.Adj (W i) y.val.val → G.Adj (W j) y.val.val → x=y) :
    k*δ ≤ (∑ i : Fin k,contacts P (W i))+
      Fintype.card {z : Exterior P Q apart // active z}+Fintype.card {x : Coordinates k q // allowed x=true} := by
  classical
  let Z := Exterior P Q apart
  let line (i : Fin k) (z : Z) := G.Adj (W i) z.val.val
  let edge (f : Coordinates k q) := G.Adj (W f.1) (Q.vertex f.2)
  let keep (x : Fin k × Fin k) := rel x && decide (¬edge (fee x))
  choose key valid using ready
  have chosen (i : Fin k) (z : Z) (hit : line i z) : line (key z) z := (valid z i hit).1
  have permitted (i : Fin k) (z : Z) (hit : line i z) (ne : i≠key z) : keep (pair i (key z))=true := by
    have other := chosen i z hit
    have ok := (valid z i hit).2
    unfold pair
    split_ifs with lt
    · exact Bool.and_eq_true_iff.mpr ⟨ok.2 lt,decide_eq_true (charged _ _ lt (ok.2 lt) z hit other)⟩
    have rev := lt_of_le_of_ne (le_of_not_gt lt) ne.symm
    exact Bool.and_eq_true_iff.mpr ⟨ok.1 rev,decide_eq_true (charged _ _ rev (ok.1 rev) z other hit)⟩
  have exterior := C16SparseTally.score line active keep used key chosen permitted
    (fun i j lt ok=>unique i j lt (Bool.and_eq_true_iff.mp ok).1)
  let A := Σ i : Fin k,{j : Fin (q+1) // G.Adj (W i) (Q.vertex j)}
  let B := {x : Fin k × Fin k // x.1<x.2 ∧ keep x=true}
  let D := {x : Coordinates k q // allowed x=true}
  let bill : A ⊕ B → D := fun u=>match u with
    | .inl a=>⟨(a.1,a.2.val),admissible _ _ a.2.property⟩
    | .inr b=>⟨fee b.val,cost.1 _ _ b.property.1 (Bool.and_eq_true_iff.mp b.property.2).1⟩
  have distinct (a : A) (b : B) : bill (.inl a) ≠ bill (.inr b) := by
    intro eq
    have project : (a.1,a.2.val)=fee b.val :=
      congrArg (fun t : D=>t.val) eq
    have deny : ¬edge (fee b.val) := of_decide_eq_true (Bool.and_eq_true_iff.mp b.property.2).2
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
        exact congrArg Sum.inr (Subtype.ext (cost.2 _ _ b.property.1 (Bool.and_eq_true_iff.mp b.property.2).1 _ _ c.property.1 (Bool.and_eq_true_iff.mp c.property.2).1 proj))
  have count := Fintype.card_le_of_injective bill inj
  rw [Fintype.card_sum,Fintype.card_sigma] at count
  change (∑ i : Fin k,contacts Q (W i))+Fintype.card B≤Fintype.card D at count
  have one (i : Fin k) : δ≤contacts P (W i)+contacts Q (W i)+Fintype.card {z : Z // line i z} := by
    let x : Outside P := ⟨W i, outside i⟩
    have pay := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  change (∑ i : Fin k,Fintype.card {z : Z // line i z}) ≤
      Fintype.card {z : Z // active z}+Fintype.card B at exterior
  change k*δ ≤ (∑ i : Fin k,contacts P (W i))+Fintype.card {z : Z // active z}+Fintype.card D
  omega

#print axioms bill
end Erdos556External.C16Charge
