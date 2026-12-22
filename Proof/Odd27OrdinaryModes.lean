module
import all Odd27OrdinaryLong
import all Odd27LateRows

namespace Erdos556External.Odd27OrdinaryModes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd27OrdinaryLongNumbers
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def mode (s : Nat) : Mode :=
  let d := Odd27Ramp.minimumDegree 27 s
  let k := Odd27LateRows.links s
  if k=20 ∧ 39≤d ∧ s+42≤4*d then .case0 else
  if k=20 ∧ 43≤d ∧ s+33≤4*d then .case1 else
  if k=20 ∧ 44≤d ∧ s+31≤4*d then .case2 else
  if k=21 ∧ 43≤d ∧ s+29≤4*d then .case3 else
  if k=22 ∧ 34≤d ∧ s+17≤4*d then .case4 else
  if k=22 ∧ 35≤d ∧ s+16≤4*d then .case5 else
  if k=23 ∧ 36≤d ∧ s+15≤4*d then .case6 else
  if k=25 ∧ 43≤d ∧ s+14≤4*d then .case7 else
  if k=26 ∧ 44≤d ∧ s+10≤4*d then .case8 else
  .case9

private def Row (s : Nat) : Prop :=
  let d := Odd27Ramp.minimumDegree 27 s
  let m := mode s
  stock m≤d ∧ s+margin m≤4*d ∧ links m=Odd27LateRows.links s

private instance (s : Nat) : Decidable (Row s) := by unfold Row;infer_instance

theorem valid (s : Fin 218) (lower : 109≤s.val) : Row s.val := by
  have all : ∀ j : Fin 218,109≤j.val → Row j.val := by decide +kernel
  exact all s lower

theorem long (close : Odd27OrdinaryLong.Closer) {V : Type} [Fintype V]
    (G : SimpleGraph V) (s : Fin 218) (order : Fintype.card V+1=s.val) (lower : 109≤s.val)
    (minimum : ∀ v,Odd27Ramp.minimumDegree 27 s.val-1≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd27LateRows.links s.val-1 → (G.induce Dᶜ).Connected)
    {p : Nat} (P : Path G.Adj (p+1)) (short : 17≤p) (roof : p≤52) : Extends P := by
  let m := mode s.val
  have certified := valid s lower
  change stock m≤Odd27Ramp.minimumDegree 27 s.val ∧
    s.val+margin m≤4*Odd27Ramp.minimumDegree 27 s.val ∧ links m=Odd27LateRows.links s.val at certified
  obtain ⟨high,enough,wide⟩ := certified
  have degreeFloor : 34≤stock m := by cases m <;> decide
  have marginFloor : 9≤margin m := by cases m <;> decide
  exact Odd27OrdinaryLong.extend G m P close (by omega) (by omega) (by omega) minimum
    (fun D small=>connected D (by omega)) short roof

#print axioms valid
#print axioms long
end Erdos556External.Odd27OrdinaryModes
