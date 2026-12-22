module
import all Odd25OrdinaryLong
import all Odd25LateRows

namespace Erdos556External.Odd25OrdinaryModes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd25OrdinaryLongNumbers
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def mode (s : Nat) : Mode :=
  let d := Odd25Ramp.minimumDegree 25 s
  let k := Odd25LateRows.links s
  if k=20 ∧ 36≤d ∧ s+19≤4*d then .case0 else
  if k=20 ∧ 37≤d ∧ s+17≤4*d then .case1 else
  if k=20 ∧ 38≤d ∧ s+15≤4*d then .case2 else
  if k=21 ∧ 33≤d ∧ s+24≤4*d then .case3 else
  if k=21 ∧ 36≤d ∧ s+16≤4*d then .case4 else
  if k=21 ∧ 37≤d ∧ s+15≤4*d then .case5 else
  if k=21 ∧ 38≤d ∧ s+14≤4*d then .case6 else
  if k=22 ∧ 33≤d ∧ s+14≤4*d then .case7 else
  if k=22 ∧ 39≤d ∧ s+13≤4*d then .case8 else
  if k=23 ∧ 39≤d ∧ s+12≤4*d then .case9 else
  if k=24 ∧ 40≤d ∧ s+11≤4*d then .case10 else
  if k=26 ∧ 41≤d ∧ s+10≤4*d then .case11 else
  .case12

private def Row (s : Nat) : Prop :=
  let d := Odd25Ramp.minimumDegree 25 s
  let m := mode s
  stock m≤d ∧ s+margin m≤4*d ∧ links m=Odd25LateRows.links s

private instance (s : Nat) : Decidable (Row s) := by unfold Row;infer_instance

theorem valid (s : Fin 202) (lower : 101≤s.val) : Row s.val := by
  have all : ∀ j : Fin 202,101≤j.val → Row j.val := by decide +kernel
  exact all s lower

theorem long (recruit : Odd26LongDetoursBlock.SparseRecruitment.{0}) (close : Odd25OrdinaryLong.Closer) {V : Type} [Fintype V]
    (G : SimpleGraph V) (s : Fin 202) (order : Fintype.card V+1=s.val) (lower : 101≤s.val)
    (minimum : ∀ v,Odd25Ramp.minimumDegree 25 s.val-1≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd25LateRows.links s.val-1 → (G.induce Dᶜ).Connected)
    {p : Nat} (P : Path G.Adj (p+1)) (short : 17≤p) (roof : p≤48) : Extends P := by
  let m := mode s.val
  have certified := valid s lower
  change stock m≤Odd25Ramp.minimumDegree 25 s.val ∧
    s.val+margin m≤4*Odd25Ramp.minimumDegree 25 s.val ∧ links m=Odd25LateRows.links s.val at certified
  obtain ⟨high,enough,wide⟩ := certified
  have degreeFloor : 33≤stock m := by cases m <;> decide
  have marginFloor : 9≤margin m := by cases m <;> decide
  exact Odd25OrdinaryLong.extend recruit G m P close (by omega) (by omega) (by omega) minimum
    (fun D small=>connected D (by omega)) short roof

#print axioms valid
#print axioms long
end Erdos556External.Odd25OrdinaryModes
