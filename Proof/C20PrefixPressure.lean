module
import all C20PrefixBlock
import all C20PrefixData5

namespace Erdos556External.C20PrefixPressure
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C28LongChordRoute (Chords digit)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 32768
universe u

def selected (i : Fin 5) : Fin 6 := i.castSucc

structure ShortPath where
  length : Nat
  code : Nat

def ShortPath.atIndex (R : ShortPath) (i : Nat) : Fin 6 :=
  ⟨digit R.code i%6,Nat.mod_lt _ (by decide)⟩

def ShortPath.valid (present : Chords 5) (R : ShortPath) (a b : Fin 6) (d : Nat) : Prop :=
  1≤R.length ∧ R.length≤d ∧ d≤R.length+1 ∧
  R.atIndex 0=a ∧ R.atIndex R.length=b ∧
  Function.Injective (fun i : Fin (R.length+1)=>R.atIndex i.val) ∧
  ∀ i : Fin R.length,present (R.atIndex i.val) (R.atIndex (i.val+1))=true

instance (present : Chords 5) (R : ShortPath) (a b : Fin 6) (d : Nat) :
    Decidable (R.valid present a b d) := by
  unfold ShortPath.valid Function.Injective
  infer_instance

def Certified (present : Chords 5) (data : Fin 5→Fin 5→Fin 6→ShortPath) : Prop :=
  ∀ a b : Fin 5,∀ d : Fin 6,a≠b →
    C20PrefixBlockTable.Forbidden a b d.val →
    (data a b d).valid present (selected a) (selected b) d.val

instance (present : Chords 5) (data : Fin 5→Fin 5→Fin 6→ShortPath) :
    Decidable (Certified present data) := by
  unfold Certified
  infer_instance

theorem restrict {V : Type u} {p : Nat} (roof : p≤17) (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (present : Chords 5)
    (known : ∀ i j,present i j=true→G.Adj (Q.vertex i) (Q.vertex j))
    (data : Fin 5→Fin 5→Fin 6→ShortPath)
    (cert : Certified present data) :
    (∑ r : Fin 5,contacts P (Q.vertex (selected r)))≤15 := by
  apply C20PrefixBlock.bound G P roof (fun r=>Q.vertex (selected r))
  intro a b i j before barred hits
  have sane : j.val-i.val≤5 := by
    rcases barred with h|h <;> omega
  by_cases same : a=b
  · subst b
    have adjacent : j.val=i.val+1 := by
      rcases barred with h|h
      · omega
      exact (h.2.2.1 rfl).elim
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
  have out (k : Fin (p+1)) (l : Fin (R.length+1)) : P.vertex k≠T.vertex l := apart k _
  exact absent (bridge_detour P T out i j before (by change R.length≤j.val-i.val at lower;omega)
    (by change j.val-i.val≤R.length+1 at upper;omega) enter leave)



private def chain (a b : Fin 5) (d : Fin 6) : ShortPath :=
  match 30*a.val+6*b.val+d.val with
  | 7 => ⟨1,16⟩
  | 8 => ⟨1,16⟩
  | 9 => ⟨2,288⟩
  | 10 => ⟨3,4896⟩
  | 11 => ⟨4,82720⟩
  | 13 => ⟨1,32⟩
  | 14 => ⟨1,32⟩
  | 15 => ⟨2,528⟩
  | 16 => ⟨3,8976⟩
  | 17 => ⟨4,144400⟩
  | 19 => ⟨1,48⟩
  | 20 => ⟨1,48⟩
  | 21 => ⟨2,784⟩
  | 22 => ⟨3,12816⟩
  | 23 => ⟨4,218128⟩
  | 26 => ⟨2,1040⟩
  | 27 => ⟨2,1040⟩
  | 28 => ⟨3,17168⟩
  | 29 => ⟨4,274960⟩
  | 31 => ⟨1,1⟩
  | 32 => ⟨1,1⟩
  | 33 => ⟨2,33⟩
  | 34 => ⟨3,801⟩
  | 35 => ⟨4,9025⟩
  | 43 => ⟨1,33⟩
  | 44 => ⟨1,33⟩
  | 45 => ⟨2,513⟩
  | 46 => ⟨3,8961⟩
  | 47 => ⟨4,131905⟩
  | 49 => ⟨1,49⟩
  | 50 => ⟨1,49⟩
  | 51 => ⟨2,769⟩
  | 52 => ⟨3,12801⟩
  | 55 => ⟨1,65⟩
  | 56 => ⟨1,65⟩
  | 57 => ⟨2,1073⟩
  | 58 => ⟨3,17153⟩
  | 59 => ⟨4,274945⟩
  | 61 => ⟨1,2⟩
  | 62 => ⟨1,2⟩
  | 63 => ⟨2,18⟩
  | 64 => ⟨3,786⟩
  | 65 => ⟨4,13330⟩
  | 67 => ⟨1,18⟩
  | 68 => ⟨1,18⟩
  | 69 => ⟨2,258⟩
  | 70 => ⟨3,4866⟩
  | 71 => ⟨4,82690⟩
  | 79 => ⟨1,50⟩
  | 80 => ⟨1,50⟩
  | 81 => ⟨2,770⟩
  | 82 => ⟨3,12546⟩
  | 83 => ⟨4,213250⟩
  | 86 => ⟨2,1042⟩
  | 87 => ⟨2,1042⟩
  | 88 => ⟨3,16642⟩
  | 89 => ⟨4,274690⟩
  | 91 => ⟨1,3⟩
  | 92 => ⟨1,3⟩
  | 93 => ⟨2,19⟩
  | 94 => ⟨3,531⟩
  | 95 => ⟨4,8515⟩
  | 97 => ⟨1,19⟩
  | 98 => ⟨1,19⟩
  | 99 => ⟨2,259⟩
  | 100 => ⟨3,4611⟩
  | 103 => ⟨1,35⟩
  | 104 => ⟨1,35⟩
  | 105 => ⟨2,515⟩
  | 106 => ⟨3,8451⟩
  | 107 => ⟨4,131395⟩
  | 115 => ⟨1,67⟩
  | 116 => ⟨1,67⟩
  | 117 => ⟨2,1043⟩
  | 118 => ⟨3,16643⟩
  | 119 => ⟨4,282883⟩
  | 122 => ⟨2,20⟩
  | 123 => ⟨2,20⟩
  | 124 => ⟨3,532⟩
  | 125 => ⟨4,12820⟩
  | 127 => ⟨1,20⟩
  | 128 => ⟨1,20⟩
  | 129 => ⟨2,308⟩
  | 130 => ⟨3,4148⟩
  | 131 => ⟨4,73780⟩
  | 134 => ⟨2,532⟩
  | 135 => ⟨2,532⟩
  | 136 => ⟨3,8212⟩
  | 137 => ⟨4,143380⟩
  | 139 => ⟨1,52⟩
  | 140 => ⟨1,52⟩
  | 141 => ⟨2,788⟩
  | 142 => ⟨3,12308⟩
  | 143 => ⟨4,204820⟩
  | _ => ⟨0,0⟩

theorem cap {V : Type u} {p : Nat} (G : SimpleGraph V) (roof : p≤17)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P)
    (known : ∀ i j,C24ChordBudgetData.known C20PrefixData.chords5 63 i j=true→G.Adj (Q.vertex i) (Q.vertex j)) :
    (∑ r : Fin 5,contacts P (Q.vertex r.castSucc))≤15 :=
  restrict roof G P Q apart absent _ known chain (by decide +kernel)

#print axioms cap
end Erdos556External.C20PrefixPressure
