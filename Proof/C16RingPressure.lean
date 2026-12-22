module
import all C16FanGrowth
import all C28LongChordRoute

namespace Erdos556External.C16RingPressure
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension C18CycleBlock
open PathDoubleSweep (contacts)
open C28LongChordRoute (digit)
open ShortExteriorSplice (ExtendsBy)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u

abbrev Links (n : Nat) := Fin (n+1) → Fin (n+1) → Bool

def cyclic {n : Nat} (a b : Fin (n+1)) : Bool :=
  decide (a.val+1=b.val ∨ b.val+1=a.val ∨ (a.val=0 ∧ b.val=n) ∨ (b.val=0 ∧ a.val=n))

structure Segment where
  length : Nat
  code : Nat

def Segment.atIndex (R : Segment) (n i : Nat) : Fin (n+1) :=
  ⟨digit R.code i%(n+1),Nat.mod_lt _ (by omega)⟩

def Segment.valid {n : Nat} (upper : Nat) (present : Links n)
    (R : Segment) (a b : Fin (n+1)) (d : Nat) : Prop :=
  1≤R.length ∧ R.length+2≤d+upper ∧ d≤R.length+1 ∧
  R.atIndex n 0=a ∧ R.atIndex n R.length=b ∧
  Function.Injective (fun i : Fin (R.length+1)=>R.atIndex n i.val) ∧
  ∀ i : Fin R.length,present (R.atIndex n i.val) (R.atIndex n (i.val+1))=true

instance {n : Nat} (upper : Nat) (present : Links n) (R : Segment) (a b : Fin (n+1)) (d : Nat) :
    Decidable (R.valid upper present a b d) := by
  unfold Segment.valid Function.Injective
  infer_instance

def Certified {k w n : Nat} (upper : Nat) (present : Links n)
    (take : Fin k→Fin (n+1)) (tab : Pattern k) (data : Fin k→Fin k→Fin w→Segment) : Prop :=
  ∀ a b : Fin k,∀ d : Fin w,a≠b →
    Forbidden w tab a b d.val →
    (data a b d).valid upper present (take a) (take b) d.val

instance {k w n : Nat} (upper : Nat) (present : Links n)
    (take : Fin k→Fin (n+1)) (tab : Pattern k) (data : Fin k→Fin k→Fin w→Segment) :
    Decidable (Certified upper present take tab data) := by
  unfold Certified
  infer_instance

theorem restrict {V : Type u} {p k n w cap upper : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) (noGrowth : ¬ExtendsBy P upper)
    (v : Fin (n+1)→V) (once : Function.Injective v)
    (outside : ∀ i j,P.vertex i≠v j)
    (present : Links n) (known : ∀ i j,present i j=true→G.Adj (v i) (v j))
    (take : Fin k→Fin (n+1))
    (roof : p<2*w) (wLo : 2≤w) (wHi : w≤8)
    (tab : Pattern k) (table : canChoose tab (cap+1) (labels k w)=false)
    (data : Fin k→Fin k→Fin w→Segment) (cert : Certified upper present take tab data) :
    (∑ r : Fin k,contacts P (v (take r)))≤2*cap := by
  apply C18CycleBlock.bound G P roof (fun r=>v (take r)) wLo wHi tab table
  intro a b i j before barred hits
  have sane : j.val-i.val<w := by
    rcases barred with h|h <;> omega
  by_cases same : a=b
  · subst b
    have adjacent : j.val=i.val+1 := by
      rcases barred with h|h
      · omega
      exact (h.2.2.1 rfl).elim
    exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P
      (v (take a)) (fun k=>outside k (take a)) i j adjacent.symm hits.1 hits.2)
  let d : Fin w := ⟨j.val-i.val,sane⟩
  let R := data a b d
  obtain ⟨positive,lower,higher,start,finish,injective,edges⟩ := cert a b d same barred
  let T : Path G.Adj (R.length+1) :=
    ⟨fun i=>v (R.atIndex n i.val),once.comp injective,fun t=>known _ _ (edges t)⟩
  have enter : G.Adj (P.vertex i) (T.vertex 0) := by
    change G.Adj (P.vertex i) (v (R.atIndex n 0))
    rw [start]
    exact hits.1.symm
  have leave : G.Adj (T.vertex (Fin.last R.length)) (P.vertex j) := by
    change G.Adj (v (R.atIndex n R.length)) (P.vertex j)
    rw [finish]
    exact hits.2
  have out (k : Fin (p+1)) (l : Fin (R.length+1)) : P.vertex k≠T.vertex l := outside k _
  exact noGrowth (C16FanGrowth.bridge P T out i j before
    (by change R.length+2≤j.val-i.val+upper at lower;omega)
    (by change j.val-i.val≤R.length+1 at higher;omega) enter leave)

theorem shorter {V : Type u} {p d upper : Nat} {edge : V→V→Prop}
    {P : Path edge (p+1)} (noGrowth : ¬ExtendsBy P upper) (le : d≤upper) :
    ¬ExtendsBy P d := by
  rintro ⟨t,lo,hi,H⟩
  exact noGrowth ⟨t,lo,le_trans hi le,H⟩

#print axioms restrict
end Erdos556External.C16RingPressure
