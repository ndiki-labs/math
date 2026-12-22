module
import all C8AnchorContacts
import all C8ExteriorCapThirteen

/-! Christian Hissibini, private. At order 24, the exterior contact and
anchored rim budgets sum to less than the required edge count. -/
namespace Erdos556External.C8Order24Profiles
open C8ExteriorProfile C8AnchorContacts
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def plainCap (m : Nat) : Nat :=
  if m=23 then 96 else if m=22 then 90 else C8RimCover.cycleCap m

def anchorSpec (m : Nat) : Option (Nat × Nat) :=
  if m=14 then some (4,35) else if m=15 then some (5,37)
  else if m=16 then some (5,53) else if m=17 then some (5,58)
  else if m=18 then some (6,64) else none

def rimFee (m : Nat) (xs : List Nat) : Nat :=
  match anchorSpec m with
  | none => plainCap m
  | some (level,cap) => if xs.any (fun v=>decide (level≤v)) then cap else plainCap m

def charge (m : Nat) (xs : List Nat) : Nat :=
  rimFee m xs+xs.sum+min (C8ExteriorCapThirteen.cap xs.length) (edgeBudget m xs)

private def sliceOK (m a : Nat) : Bool :=
  (catalogue (outlet m) (24-m-1) a).all (fun xs=>decide (charge m (a::xs)<116))

private def fullOK (m : Nat) : Bool :=
  (catalogue (outlet m) (24-m) 0).all (fun xs=>decide (charge m xs<116))
private theorem slice12v0 : sliceOK 12 0=true := by decide +kernel
private theorem slice12v1 : sliceOK 12 1=true := by decide +kernel
private theorem slice12v2 : sliceOK 12 2=true := by decide +kernel
private theorem slice12v3 : sliceOK 12 3=true := by decide +kernel
private theorem slice12v4 : sliceOK 12 4=true := by decide +kernel
private theorem slice12v5 : sliceOK 12 5=true := by decide +kernel

private theorem slices12 (a : Nat) (bound : a≤5) : sliceOK 12 a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice12v0
  · exact slice12v1
  · exact slice12v2
  · exact slice12v3
  · exact slice12v4
  · exact slice12v5
private theorem slice14v0 : sliceOK 14 0=true := by decide +kernel
private theorem slice14v1 : sliceOK 14 1=true := by decide +kernel
private theorem slice14v2 : sliceOK 14 2=true := by decide +kernel
private theorem slice14v3 : sliceOK 14 3=true := by decide +kernel
private theorem slice14v4 : sliceOK 14 4=true := by decide +kernel
private theorem slice14v5 : sliceOK 14 5=true := by decide +kernel
private theorem slice14v6 : sliceOK 14 6=true := by decide +kernel

private theorem slices14 (a : Nat) (bound : a≤6) : sliceOK 14 a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice14v0
  · exact slice14v1
  · exact slice14v2
  · exact slice14v3
  · exact slice14v4
  · exact slice14v5
  · exact slice14v6
private theorem slice15v0 : sliceOK 15 0=true := by decide +kernel
private theorem slice15v1 : sliceOK 15 1=true := by decide +kernel
private theorem slice15v2 : sliceOK 15 2=true := by decide +kernel
private theorem slice15v3 : sliceOK 15 3=true := by decide +kernel
private theorem slice15v4 : sliceOK 15 4=true := by decide +kernel
private theorem slice15v5 : sliceOK 15 5=true := by decide +kernel
private theorem slice15v6 : sliceOK 15 6=true := by decide +kernel

private theorem slices15 (a : Nat) (bound : a≤6) : sliceOK 15 a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice15v0
  · exact slice15v1
  · exact slice15v2
  · exact slice15v3
  · exact slice15v4
  · exact slice15v5
  · exact slice15v6
private theorem slice16v0 : sliceOK 16 0=true := by decide +kernel
private theorem slice16v1 : sliceOK 16 1=true := by decide +kernel
private theorem slice16v2 : sliceOK 16 2=true := by decide +kernel
private theorem slice16v3 : sliceOK 16 3=true := by decide +kernel
private theorem slice16v4 : sliceOK 16 4=true := by decide +kernel
private theorem slice16v5 : sliceOK 16 5=true := by decide +kernel
private theorem slice16v6 : sliceOK 16 6=true := by decide +kernel

private theorem slices16 (a : Nat) (bound : a≤6) : sliceOK 16 a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice16v0
  · exact slice16v1
  · exact slice16v2
  · exact slice16v3
  · exact slice16v4
  · exact slice16v5
  · exact slice16v6
private theorem slice17v0 : sliceOK 17 0=true := by decide +kernel
private theorem slice17v1 : sliceOK 17 1=true := by decide +kernel
private theorem slice17v2 : sliceOK 17 2=true := by decide +kernel
private theorem slice17v3 : sliceOK 17 3=true := by decide +kernel
private theorem slice17v4 : sliceOK 17 4=true := by decide +kernel
private theorem slice17v5 : sliceOK 17 5=true := by decide +kernel
private theorem slice17v6 : sliceOK 17 6=true := by decide +kernel
private theorem slice17v7 : sliceOK 17 7=true := by decide +kernel

private theorem slices17 (a : Nat) (bound : a≤7) : sliceOK 17 a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice17v0
  · exact slice17v1
  · exact slice17v2
  · exact slice17v3
  · exact slice17v4
  · exact slice17v5
  · exact slice17v6
  · exact slice17v7

private theorem full13 : fullOK 13=true := by decide +kernel

private theorem full18 : fullOK 18=true := by decide +kernel

private theorem full19 : fullOK 19=true := by decide +kernel

private theorem full20 : fullOK 20=true := by decide +kernel

private theorem full21 : fullOK 21=true := by decide +kernel

private theorem full22 : fullOK 22=true := by decide +kernel

private theorem full23 : fullOK 23=true := by decide +kernel

private theorem useSlices {m : Nat} (hi : m≤23)
    (known : ∀ a,a≤outlet m → sliceOK m a=true) {xs : List Nat}
    (inRows : xs∈catalogue (outlet m) (24-m) 0) : charge m xs<116 := by
  have split : 24-m=24-m-1+1 := by omega
  rw [split,catalogue] at inRows
  obtain ⟨a,entry,hit⟩ := List.mem_flatMap.mp inRows
  obtain ⟨rest,sequence,rfl⟩ := List.mem_map.mp hit
  have cap : a≤outlet m := by
    have lt := List.mem_range.mp (List.mem_filter.mp entry).1
    omega
  exact of_decide_eq_true (List.all_eq_true.mp (known a cap) rest sequence)

theorem bound {m : Nat} (lo : 12≤m) (hi : m≤23)
    {xs : List Nat} (h : xs∈catalogue (outlet m) (24-m) 0) : charge m xs<116 := by
  have which : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨
      m=21 ∨ m=22 ∨ m=23 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact useSlices hi slices12 h
  · exact of_decide_eq_true (List.all_eq_true.mp full13 xs h)
  · exact useSlices hi slices14 h
  · exact useSlices hi slices15 h
  · exact useSlices hi slices16 h
  · exact useSlices hi slices17 h
  · exact of_decide_eq_true (List.all_eq_true.mp full18 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full19 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full20 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full21 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full22 xs h)
  exact of_decide_eq_true (List.all_eq_true.mp full23 xs h)

end Erdos556External.C8Order24Profiles
