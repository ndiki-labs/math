module
import all C14Route

namespace Erdos556External.C14Tally
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open C16SparseTally (pair)
open C14Route
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
universe u

abbrev Rules (k : Nat) := Fin k→Fin k→Nat
abbrev Budget (k : Nat) := Fin k→Fin 6→Bool

def eligible {k n : Nat} (take : Fin k→Fin n) (i j : Fin k) : Prop :=
  (take i).val≠0 ∨ (take j).val≠5

instance {k n : Nat} (take : Fin k→Fin n) (i j : Fin k) : Decidable (eligible take i j) := by
  unfold eligible
  infer_instance

def keep {n k : Nat} (take : Fin k→Fin n) (rule : Rules k) (a : Fin k×Fin k) : Bool :=
  decide (eligible take a.1 a.2 ∧ rule a.1 a.2=0)

def ValidTable {n k : Nat} (take : Fin k→Fin n) (known : Link n) (rule : Rules k) : Prop :=
  ∀ i j : Fin k,i<j → eligible take i j →
    if rule i j=0 then (take i).val<(take j).val ∧ (take j).val<6
    else Valid known (take i) (take j) (rule i j)

instance {n k : Nat} (take : Fin k→Fin n) (known : Link n) (rule : Rules k) :
    Decidable (ValidTable take known rule) := by
  unfold ValidTable
  infer_instance

def Affordable {n k : Nat} (take : Fin k→Fin n) (permit : Budget k) (rule : Rules k) (bound : Nat) : Prop :=
  Fintype.card {x : Fin k × Fin 6 // permit x.1 x.2=true} +
  Fintype.card {x : Fin k × Fin k // x.1<x.2 ∧ keep take rule x=true} ≤ bound

instance {n k : Nat} (take : Fin k→Fin n) (permit : Budget k) (rule : Rules k) (bound : Nat) :
    Decidable (Affordable take permit rule bound) := by
  unfold Affordable
  infer_instance

open scoped Classical

theorem score {V : Type u} [Fintype V] {n k δ bound : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (missing : ¬C16Shift.Target (G:=G) P Q apart)
    (lower : 6≤n) (v : Fin n→V) (once : Function.Injective v)
    (base : ∀ (i : Fin n) (j : Fin 6),i.val=j.val→v i=Q.vertex j)
    (out : ∀ i j,P.vertex i≠v j)
    (take : Fin k→Fin n) (known : Link n) (permit : Budget k) (rule : Rules k)
    (sound : ∀ i j,known i j=true→G.Adj (v i) (v j))
    (possible : ∀ i j,G.Adj (v (take i)) (Q.vertex j)→permit i j=true)
    (table : ValidTable take known rule) (pay : Affordable take permit rule bound)
    (active : Exterior P Q apart→Prop)
    (used : ∀ i (z : Exterior P Q apart),G.Adj (v (take i)) z.val.val → active z)
    (fresh : ∀ z : Exterior P Q apart,active z→∀ i,v i≠z.val.val)
    (ready : ∀ z : Exterior P Q apart, ∃ a : Fin k,∀ i,G.Adj (v (take i)) z.val.val →
      G.Adj (v (take a)) z.val.val ∧ (a < i → eligible take a i) ∧ (i<a → eligible take i a)) :
    k*δ ≤ (∑ i : Fin k,contacts P (v (take i)))+
      Fintype.card {z : Exterior P Q apart // active z}+bound := by
  classical
  let Z := Exterior P Q apart
  let W (i : Fin k) := v (take i)
  let line (i : Fin k) (z : Z) := G.Adj (W i) z.val.val
  choose key valid using ready
  have chosen (i : Fin k) (z : Z) (hit : line i z) : line (key z) z := (valid z i hit).1
  have test (i j : Fin k) (lt : i<j) (ok : eligible take i j) (z : Z)
      (iz : line i z) (jz : line j z) : keep take rule (i,j)=true := by
    apply decide_eq_true
    refine ⟨ok,?_⟩
    change rule i j=0
    by_contra ne
    have proof := table i j lt ok
    rw [ite_eq_right ne] at proof
    exact forbid G P Q apart absent lower v once base out known sound (take i) (take j) (rule i j)
      proof z (fresh z (used i z iz)) iz jz
  have permitted (i : Fin k) (z : Z) (hit : line i z) (ne : i≠key z) :
      keep take rule (pair i (key z))=true := by
    have other := chosen i z hit
    have ok := (valid z i hit).2
    unfold pair
    split_ifs with lt
    · exact test _ _ lt (ok.2 lt) z hit other
    have rev := lt_of_le_of_ne (le_of_not_gt lt) ne.symm
    exact test _ _ rev (ok.1 rev) z other hit
  have unique (i j : Fin k) (lt : i<j) (ok : keep take rule (i,j)=true) (x y : Z)
      (ix : line i x) (jx : line j x) (iy : line i y) (jy : line j y) : x=y := by
    have ⟨live,eq⟩ : eligible take i j ∧ rule i j=0 := of_decide_eq_true ok
    have proof := table i j lt live
    rw [ite_eq_left eq] at proof
    let a : Fin 6 := ⟨(take i).val,by omega⟩
    let b : Fin 6 := ⟨(take j).val,proof.2⟩
    unfold line W at ix jx iy jy
    rw [base _ a rfl] at ix iy
    rw [base _ b rfl] at jx jy
    have usable : C16Shift.eligible (q:=5) (a,b)=true := by
      apply decide_eq_true
      change 0 < (take i).val ∨ (take j).val<5
      unfold eligible at live
      omega
    exact C16Shift.unique absent missing a b proof.1 usable x y ix jx iy jy
  have external := C16SparseTally.score line active (keep take rule) used key chosen permitted unique
  let A := Σ i : Fin k,{j : Fin 6 // G.Adj (W i) (Q.vertex j)}
  let B := {x : Fin k × Fin 6 // permit x.1 x.2=true}
  let map (x : A) : B := ⟨(x.1,x.2.val),possible _ _ x.2.property⟩
  have injective : Function.Injective map := by
    rintro ⟨i,j,h⟩ ⟨a,b,e⟩ eq
    have same : (i,j)=(a,b) := congrArg (fun x : B=>x.val) eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rfl
  have internal := Fintype.card_le_of_injective map injective
  rw [Fintype.card_sigma] at internal
  let D := {x : Fin k × Fin k // x.1<x.2 ∧ keep take rule x=true}
  change Fintype.card B+Fintype.card D≤bound at pay
  change (∑ i : Fin k,contacts Q (W i))≤Fintype.card B at internal
  change (∑ i : Fin k,Fintype.card {z : Z // line i z}) ≤
      Fintype.card {z : Z // active z}+Fintype.card D at external
  have one (i : Fin k) : δ≤contacts P (W i)+contacts Q (W i)+Fintype.card {z : Z // line i z} := by
    let x : Outside P := ⟨W i,fun j=>out j (take i)⟩
    have lo := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at lo
    exact lo
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  change k*δ ≤ (∑ i : Fin k,contacts P (W i))+Fintype.card {z : Z // active z}+bound
  omega

#print axioms score
end Erdos556External.C14Tally

namespace Erdos556External.C14Tally
open scoped BigOperators
private def encode {m : Nat} (flags : Fin m→Bool) : Nat :=
  ∑ i : Fin m,if flags i then 2^i.val else 0

theorem options {m : Nat} (small : m≤5) (flags : Fin m→Bool) :
    ∃ mask : Fin (2^m),∀ i,mask.val.testBit i.val=flags i := by
  have good : encode flags<2^m ∧ ∀ i,(encode flags).testBit i.val=flags i := by
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl <;>
      revert flags <;> decide +kernel
  exact ⟨⟨encode flags,good.1⟩,good.2⟩
end Erdos556External.C14Tally
