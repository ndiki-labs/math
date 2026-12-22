module
import all Odd32Numbers
import all EvenCyclicDepartureCapacity
import all Odd32LongDetoursBlock

namespace Erdos556External.Odd32PaidLongNumbers
open Odd32LongDetoursBlock
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def degree (s : Nat) : Nat := Odd32Ramp.minimumDegree 32 s-1
def surplus (s : Nat) : Nat := 4*Odd32Ramp.minimumDegree 32 s-s-3
def hits (s p : Nat) : Nat := min (Odd32LateRows.links s-1) (p+1)

def width (s p : Nat) : Nat :=
  ((List.range (p+1)).find? fun w=>decide (8≤w ∧
    EvenCyclicDepartureCapacity.blockCapacity p w < hits s p)).getD 8

def limit (p q : Nat) : Nat :=
  if p=45 ∧ q=10 then 27 else if p=61 ∧ q=18 then 19
  else (p+q+1)/((q+1)/4)

def Budget (s p q a : Nat) : Prop :=
  3*(a-1)+3*q+limit p q<surplus s+p+8 ∧
    contactCap p a+a*((q+2)/2)<surplus s+(a-4)*degree s+p+q+2+a

instance (s p q a : Nat) : Decidable (Budget s p q a) := by
  unfold Budget
  infer_instance

def Ready (s p : Nat) : Prop :=
  7≤hits s p ∧ 8≤width s p ∧ p+6≤4*(degree s-(hits s p-1)) ∧
    EvenCyclicDepartureCapacity.blockCapacity p (width s p)<hits s p ∧
    ∀ q : Fin 64,7≤q.val → q.val+2≤width s p → (Budget s p q 4 ∨ Budget s p q 5 ∨ Budget s p q 6)

instance (s p : Nat) : Decidable (Ready s p) := by
  unfold Ready
  infer_instance

private def Table (s : Nat) : Prop := ∀ p : Fin 63,17≤ p.val → Ready s p

private instance (s : Nat) : Decidable (Table s) := by
  unfold Table
  infer_instance

private theorem at135 : Table 135 := by decide +kernel

private theorem at136 : Table 136 := by decide +kernel

private theorem at162 : Table 162 := by decide +kernel

private theorem at163 : Table 163 := by decide +kernel

private theorem at164 : Table 164 := by decide +kernel

private theorem at165 : Table 165 := by decide +kernel

private theorem at166 : Table 166 := by decide +kernel

private theorem at167 : Table 167 := by decide +kernel

private theorem at168 : Table 168 := by decide +kernel

private theorem at169 : Table 169 := by decide +kernel

private theorem at170 : Table 170 := by decide +kernel

private theorem at171 : Table 171 := by decide +kernel

private theorem at172 : Table 172 := by decide +kernel

private theorem at173 : Table 173 := by decide +kernel

private theorem at174 : Table 174 := by decide +kernel

private theorem at175 : Table 175 := by decide +kernel

private theorem at176 : Table 176 := by decide +kernel

private theorem at177 : Table 177 := by decide +kernel

private theorem at178 : Table 178 := by decide +kernel

private theorem at179 : Table 179 := by decide +kernel

private theorem at180 : Table 180 := by decide +kernel

private theorem covered (s : Fin 258) (paid : Odd32LateRows.links s.val<26) :
    s.val=135 ∨ s.val=136 ∨ s.val=162 ∨ s.val=163 ∨ s.val=164 ∨
    s.val=165 ∨ s.val=166 ∨ s.val=167 ∨ s.val=168 ∨ s.val=169 ∨
    s.val=170 ∨ s.val=171 ∨ s.val=172 ∨ s.val=173 ∨ s.val=174 ∨
    s.val=175 ∨ s.val=176 ∨ s.val=177 ∨ s.val=178 ∨ s.val=179 ∨
    s.val=180 := by
  have audited : ∀ s : Fin 258,Odd32LateRows.links s.val<26 →
    s.val=135 ∨ s.val=136 ∨ s.val=162 ∨ s.val=163 ∨ s.val=164 ∨
    s.val=165 ∨ s.val=166 ∨ s.val=167 ∨ s.val=168 ∨ s.val=169 ∨
    s.val=170 ∨ s.val=171 ∨ s.val=172 ∨ s.val=173 ∨ s.val=174 ∨
    s.val=175 ∨ s.val=176 ∨ s.val=177 ∨ s.val=178 ∨ s.val=179 ∨
    s.val=180 := by decide +kernel
  exact audited s paid

theorem ready (s : Fin 258) (paid : Odd32LateRows.links s.val<26) {p : Nat}
    (lo : 17≤p) (hi : p≤62) : Ready s.val p := by
  have table : Table s.val := by
    rcases covered s paid with eq1|eq2|eq3|eq4|eq5|eq6|eq7|eq8|eq9|eq10|eq11|eq12|eq13|eq14|eq15|eq16|eq17|eq18|eq19|eq20|eq21
    · rw [eq1];exact at135
    · rw [eq2];exact at136
    · rw [eq3];exact at162
    · rw [eq4];exact at163
    · rw [eq5];exact at164
    · rw [eq6];exact at165
    · rw [eq7];exact at166
    · rw [eq8];exact at167
    · rw [eq9];exact at168
    · rw [eq10];exact at169
    · rw [eq11];exact at170
    · rw [eq12];exact at171
    · rw [eq13];exact at172
    · rw [eq14];exact at173
    · rw [eq15];exact at174
    · rw [eq16];exact at175
    · rw [eq17];exact at176
    · rw [eq18];exact at177
    · rw [eq19];exact at178
    · rw [eq20];exact at179
    · rw [eq21];exact at180
  exact table ⟨p,by omega⟩ lo

#print axioms ready
end Erdos556External.Odd32PaidLongNumbers
