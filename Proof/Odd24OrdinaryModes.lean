module
import all Odd24OrdinaryLong
import all Odd24LateRows

namespace Erdos556External.Odd24OrdinaryModes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd24OrdinaryLongNumbers
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def mode (s : Nat) : Mode :=
  let d := Odd24Ramp.minimumDegree 24 s
  let k := Odd24LateRows.links s
  if k=19 ∧ 32≤d ∧ s+29≤4*d then .case0 else
  if k=19 ∧ 35≤d ∧ s+18≤4*d then .case1 else
  if k=19 ∧ 36≤d ∧ s+17≤4*d then .case2 else
  if k=19 ∧ 37≤d ∧ s+16≤4*d then .case3 else
  if k=19 ∧ 38≤d ∧ s+15≤4*d then .case4 else
  if k=19 ∧ 39≤d ∧ s+14≤4*d then .case5 else
  if k=20 ∧ 38≤d ∧ s+14≤4*d then .case6 else
  if k=20 ∧ 40≤d ∧ s+13≤4*d then .case7 else
  if k=21 ∧ 34≤d ∧ s+17≤4*d then .case8 else
  if k=21 ∧ 37≤d ∧ s+13≤4*d then .case9 else
  if k=22 ∧ 32≤d ∧ s+13≤4*d then .case10 else
  if k=22 ∧ 38≤d ∧ s+12≤4*d then .case11 else
  if k=24 ∧ 39≤d ∧ s+11≤4*d then .case12 else
  .case13

private def Row (s : Nat) : Prop :=
  let d := Odd24Ramp.minimumDegree 24 s
  let m := mode s
  stock m≤d ∧ s+margin m≤4*d ∧ links m=Odd24LateRows.links s

private instance (s : Nat) : Decidable (Row s) := by unfold Row;infer_instance

theorem valid (s : Fin 194) (lower : 97≤s.val) : Row s.val := by
  have all : ∀ j : Fin 194,97≤j.val → Row j.val := by decide +kernel
  exact all s lower

theorem long (recruit : Odd26LongDetoursBlock.SparseRecruitment.{0}) (close : Odd24OrdinaryLong.Closer) {V : Type} [Fintype V]
    (G : SimpleGraph V) (s : Fin 194) (order : Fintype.card V+1=s.val) (lower : 97≤s.val)
    (minimum : ∀ v,Odd24Ramp.minimumDegree 24 s.val-1≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd24LateRows.links s.val-1 → (G.induce Dᶜ).Connected)
    {p : Nat} (P : Path G.Adj (p+1)) (short : 17≤p) (roof : p≤46) : Extends P := by
  let m := mode s.val
  have certified := valid s lower
  change stock m≤Odd24Ramp.minimumDegree 24 s.val ∧
    s.val+margin m≤4*Odd24Ramp.minimumDegree 24 s.val ∧ links m=Odd24LateRows.links s.val at certified
  obtain ⟨high,enough,wide⟩ := certified
  have degreeFloor : 32≤stock m := by cases m <;> decide
  have marginFloor : 9≤margin m := by cases m <;> decide
  exact Odd24OrdinaryLong.extend recruit G m P close (by omega) (by omega) (by omega) minimum
    (fun D small=>connected D (by omega)) short roof

#print axioms valid
#print axioms long
end Erdos556External.Odd24OrdinaryModes
