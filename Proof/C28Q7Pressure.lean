module
import all C28Q7Block
import all C28LongTree

namespace Erdos556External.C28Q7Pressure
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C28LongChordRoute (Chords digit)
open scoped BigOperators
set_option autoImplicit false
universe u

def selected (i : Fin 4) : Fin 8 :=
  ⟨match i.val with | 0=>1 | 1=>3 | 2=>4 | _=>6,by split <;> decide⟩

structure ShortPath where
  length : Nat
  code : Nat

def ShortPath.atIndex (R : ShortPath) (i : Nat) : Fin 8 :=
  ⟨digit R.code i%8,Nat.mod_lt _ (by decide)⟩

def ShortPath.valid (present : Chords 7) (R : ShortPath) (a b : Fin 8) (d : Nat) : Prop :=
  1≤R.length ∧ R.length≤d ∧ d≤R.length+1 ∧
  R.atIndex 0=a ∧ R.atIndex R.length=b ∧
  Function.Injective (fun i : Fin (R.length+1)=>R.atIndex i.val) ∧
  ∀ i : Fin R.length,present (R.atIndex i.val) (R.atIndex (i.val+1))=true

instance (present : Chords 7) (R : ShortPath) (a b : Fin 8) (d : Nat) :
    Decidable (R.valid present a b d) := by
  unfold ShortPath.valid Function.Injective
  infer_instance

def Certified (present : Chords 7) (mirror : Bool) (data : Fin 4→Fin 4→Fin 6→ShortPath) : Prop :=
  ∀ a b : Fin 4,∀ d : Fin 6,a≠b →
    C28Q7BlockTable.Forbidden mirror a b d.val →
    (data a b d).valid present (selected a) (selected b) d.val

instance (present : Chords 7) (mirror : Bool) (data : Fin 4→Fin 4→Fin 6→ShortPath) :
    Decidable (Certified present mirror data) := by
  unfold Certified
  infer_instance

theorem restrict {V : Type u} (G : SimpleGraph V)
    (P : Path G.Adj 24) (Q : Path G.Adj 8) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (present : Chords 7)
    (known : ∀ i j,present i j=true→G.Adj (Q.vertex i) (Q.vertex j))
    (mirror : Bool) (data : Fin 4→Fin 4→Fin 6→ShortPath)
    (cert : Certified present mirror data) :
    (∑ r : Fin 4,contacts P (Q.vertex (selected r)))≤20 := by
  apply C28Q7Block.bound G P (fun r=>Q.vertex (selected r)) mirror
  intro a b i j before barred hits
  have sane : j.val-i.val≤5 := by
    rcases barred with h|h|h
    all_goals omega
  by_cases same : a=b
  · subst b
    have adjacent : j.val=i.val+1 := by
      rcases barred with h|h|h
      · omega
      · exact (h.2.1 rfl).elim
      exact (h.2.2 rfl).elim
    exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P
      (Q.vertex (selected a)) (fun k=>apart k (selected a)) i j adjacent.symm hits.1 hits.2)
  let d : Fin 6 := ⟨j.val-i.val,by omega⟩
  let R := data a b d
  obtain ⟨positive,lower,upper,first,last,once,edges⟩ := cert a b d same barred
  let T : Path G.Adj (R.length+1) :=
    ⟨fun i=>Q.vertex (R.atIndex i.val),Q.injective.comp once,fun t=>known _ _ (edges t)⟩
  have enter : G.Adj (P.vertex i) (T.vertex 0) := by
    change G.Adj (P.vertex i) (Q.vertex (R.atIndex 0))
    rw [first]
    exact hits.1.symm
  have leave : G.Adj (T.vertex (Fin.last R.length)) (P.vertex j) := by
    change G.Adj (Q.vertex (R.atIndex R.length)) (P.vertex j)
    rw [last]
    exact hits.2
  have out (k : Fin 24) (l : Fin (R.length+1)) : P.vertex k≠T.vertex l := apart k _
  exact absent (bridge_detour P T out i j before (by change R.length≤j.val-i.val at lower;omega)
    (by change j.val-i.val≤R.length+1 at upper;omega) enter leave)

def specialCP (rule : C28LongRuleData.Rule 7) (p : Nat) : Nat :=
  if p=23 then 20 else rule.basicPCap p

theorem special_bound (mask : Nat) (rule : C28LongRuleData.Rule 7)
    (goodOrder : rule.validOrder (C28ChordBounds.chord mask)=true)
    (exactRows : rule.rows=(Finset.univ.image selected))
    (mirror : Bool) (data : Fin 4→Fin 4→Fin 6→ShortPath)
    (cert : Certified (C28ChordBounds.chord mask) mirror data) :
    C28LongTree.Bounds.{u} 7 mask rule (specialCP rule) := by
  intro V inst p G P Q apart pLo pHi qLo qHi known absent
  by_cases first : p=23
  · subst p
    have inj : Function.Injective selected := by decide +kernel
    rw [exactRows,Finset.sum_image (fun a _ b _ eq=>inj eq)]
    exact restrict G P Q apart absent (C28ChordBounds.chord mask) known mirror data cert
  simp only [specialCP,ite_eq_right first]
  exact C28LongProof.basic_p G P Q apart absent (C28ChordBounds.chord mask) known rule goodOrder

#print axioms restrict
#print axioms special_bound
end Erdos556External.C28Q7Pressure
