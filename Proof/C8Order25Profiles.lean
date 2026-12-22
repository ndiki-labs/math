module
import all C8Order25Contacts

/-! Christian Hissibini, private. Verified edge budgets for the order-25
exterior profiles, with the applicable anchored rim charges. -/
namespace Erdos556External.C8Order25Profiles
open C8ExteriorProfile C8Order25Contacts
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def plainCap (m : Nat) : Nat :=
  if m=24 then 103 else C8Order24Profiles.plainCap m

def anchorSpecs (m : Nat) : List (Nat × Nat) :=
  if m=12 then [(4,19)] else if m=13 then [(4,29)] else if m=14 then [(4,35)]
  else if m=15 then [(4,46),(5,37)] else if m=16 then [(5,49)]
  else if m=17 then [(4,65),(5,55),(6,53)] else if m=18 then [(5,59),(6,56)]
  else if m=19 then [(6,67)] else []

def entryFee (m : Nat) (xs : List Nat) (spec : Nat × Nat) : Nat :=
  if xs.any (fun v=>decide (spec.1≤v)) then spec.2 else plainCap m

def rimFee (m : Nat) (xs : List Nat) : Nat := ((anchorSpecs m).map (entryFee m xs)).foldr min (plainCap m)

def charge (m : Nat) (xs : List Nat) : Nat :=
  rimFee m xs+xs.sum+min (C8ExteriorCapThirteen.cap xs.length) (edgeBudget m xs)

private def sliceOK (m : Nat) (first : List Nat) (low : Nat) : Bool :=
  (catalogue (outlet m) (25-m-first.length) low).all (fun rest=>decide (charge m (first++rest)<120))

private theorem combine {m : Nat} (hi : m≤23) (cover : ∀ b,b≤outlet m → sliceOK m [0,b] b=true) :
    sliceOK m [0] 0=true := by
  let count := 25-m-2
  have length : 25-m-1=count+1 := by omega
  apply List.all_eq_true.mpr
  intro rest mem
  change rest∈catalogue (outlet m) (25-m-1) 0 at mem
  rw [length,catalogue] at mem
  obtain ⟨b,within,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨tail,row,rfl⟩ := List.mem_map.mp entry
  have bCap : b≤outlet m := by have core := List.mem_range.mp (List.mem_filter.mp within).1;omega
  exact List.all_eq_true.mp (cover b bCap) tail row

private theorem combineTwice {m : Nat} (hi : m≤22)
    (cover : ∀ b,b≤outlet m → sliceOK m [0,0,b] b=true) :
    sliceOK m [0,0] 0=true := by
  let count := 25-m-3
  have length : 25-m-2=count+1 := by omega
  apply List.all_eq_true.mpr
  intro rest mem
  change rest∈catalogue (outlet m) (25-m-2) 0 at mem
  rw [length,catalogue] at mem
  obtain ⟨b,within,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨tail,row,rfl⟩ := List.mem_map.mp entry
  have bCap : b≤outlet m := by have core := List.mem_range.mp (List.mem_filter.mp within).1;omega
  exact List.all_eq_true.mp (cover b bCap) tail row

private theorem slice12ZeroZero0 : sliceOK 12 [0,0,0] 0=true := by decide +kernel
private theorem slice12ZeroZero1 : sliceOK 12 [0,0,1] 1=true := by decide +kernel
private theorem slice12ZeroZero2 : sliceOK 12 [0,0,2] 2=true := by decide +kernel
private theorem slice12ZeroZero3 : sliceOK 12 [0,0,3] 3=true := by decide +kernel
private theorem slice12ZeroZero4 : sliceOK 12 [0,0,4] 4=true := by decide +kernel
private theorem slice12ZeroZero5 : sliceOK 12 [0,0,5] 5=true := by decide +kernel

private theorem slice12Zero0 : sliceOK 12 [0,0] 0=true := by
  apply combineTwice (by decide)
  intro b bound
  change b≤5 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice12ZeroZero0
  · exact slice12ZeroZero1
  · exact slice12ZeroZero2
  · exact slice12ZeroZero3
  · exact slice12ZeroZero4
  · exact slice12ZeroZero5

private theorem slice12Zero1 : sliceOK 12 [0,1] 1=true := by decide +kernel
private theorem slice12Zero2 : sliceOK 12 [0,2] 2=true := by decide +kernel
private theorem slice12Zero3 : sliceOK 12 [0,3] 3=true := by decide +kernel
private theorem slice12Zero4 : sliceOK 12 [0,4] 4=true := by decide +kernel
private theorem slice12Zero5 : sliceOK 12 [0,5] 5=true := by decide +kernel
private theorem single12v0 : sliceOK 12 [0] 0=true := by
  apply combine (by decide)
  intro b bound
  change b≤5 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice12Zero0
  · exact slice12Zero1
  · exact slice12Zero2
  · exact slice12Zero3
  · exact slice12Zero4
  · exact slice12Zero5

private theorem slice14ZeroZero0 : sliceOK 14 [0,0,0] 0=true := by decide +kernel
private theorem slice14ZeroZero1 : sliceOK 14 [0,0,1] 1=true := by decide +kernel
private theorem slice14ZeroZero2 : sliceOK 14 [0,0,2] 2=true := by decide +kernel
private theorem slice14ZeroZero3 : sliceOK 14 [0,0,3] 3=true := by decide +kernel
private theorem slice14ZeroZero4 : sliceOK 14 [0,0,4] 4=true := by decide +kernel
private theorem slice14ZeroZero5 : sliceOK 14 [0,0,5] 5=true := by decide +kernel
private theorem slice14ZeroZero6 : sliceOK 14 [0,0,6] 6=true := by decide +kernel

private theorem slice14Zero0 : sliceOK 14 [0,0] 0=true := by
  apply combineTwice (by decide)
  intro b bound
  change b≤6 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice14ZeroZero0
  · exact slice14ZeroZero1
  · exact slice14ZeroZero2
  · exact slice14ZeroZero3
  · exact slice14ZeroZero4
  · exact slice14ZeroZero5
  · exact slice14ZeroZero6

private theorem slice14Zero1 : sliceOK 14 [0,1] 1=true := by decide +kernel
private theorem slice14Zero2 : sliceOK 14 [0,2] 2=true := by decide +kernel
private theorem slice14Zero3 : sliceOK 14 [0,3] 3=true := by decide +kernel
private theorem slice14Zero4 : sliceOK 14 [0,4] 4=true := by decide +kernel
private theorem slice14Zero5 : sliceOK 14 [0,5] 5=true := by decide +kernel
private theorem slice14Zero6 : sliceOK 14 [0,6] 6=true := by decide +kernel
private theorem single14v0 : sliceOK 14 [0] 0=true := by
  apply combine (by decide)
  intro b bound
  change b≤6 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice14Zero0
  · exact slice14Zero1
  · exact slice14Zero2
  · exact slice14Zero3
  · exact slice14Zero4
  · exact slice14Zero5
  · exact slice14Zero6

private theorem slice15ZeroZero0 : sliceOK 15 [0,0,0] 0=true := by decide +kernel
private theorem slice15ZeroZero1 : sliceOK 15 [0,0,1] 1=true := by decide +kernel
private theorem slice15ZeroZero2 : sliceOK 15 [0,0,2] 2=true := by decide +kernel
private theorem slice15ZeroZero3 : sliceOK 15 [0,0,3] 3=true := by decide +kernel
private theorem slice15ZeroZero4 : sliceOK 15 [0,0,4] 4=true := by decide +kernel
private theorem slice15ZeroZero5 : sliceOK 15 [0,0,5] 5=true := by decide +kernel
private theorem slice15ZeroZero6 : sliceOK 15 [0,0,6] 6=true := by decide +kernel

private theorem slice15Zero0 : sliceOK 15 [0,0] 0=true := by
  apply combineTwice (by decide)
  intro b bound
  change b≤6 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice15ZeroZero0
  · exact slice15ZeroZero1
  · exact slice15ZeroZero2
  · exact slice15ZeroZero3
  · exact slice15ZeroZero4
  · exact slice15ZeroZero5
  · exact slice15ZeroZero6

private theorem slice15Zero1 : sliceOK 15 [0,1] 1=true := by decide +kernel
private theorem slice15Zero2 : sliceOK 15 [0,2] 2=true := by decide +kernel
private theorem slice15Zero3 : sliceOK 15 [0,3] 3=true := by decide +kernel
private theorem slice15Zero4 : sliceOK 15 [0,4] 4=true := by decide +kernel
private theorem slice15Zero5 : sliceOK 15 [0,5] 5=true := by decide +kernel
private theorem slice15Zero6 : sliceOK 15 [0,6] 6=true := by decide +kernel
private theorem single15v0 : sliceOK 15 [0] 0=true := by
  apply combine (by decide)
  intro b bound
  change b≤6 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice15Zero0
  · exact slice15Zero1
  · exact slice15Zero2
  · exact slice15Zero3
  · exact slice15Zero4
  · exact slice15Zero5
  · exact slice15Zero6

private theorem single12v1 : sliceOK 12 [1] 1=true := by decide +kernel
private theorem single12v2 : sliceOK 12 [2] 2=true := by decide +kernel
private theorem single12v3 : sliceOK 12 [3] 3=true := by decide +kernel
private theorem single12v4 : sliceOK 12 [4] 4=true := by decide +kernel
private theorem single12v5 : sliceOK 12 [5] 5=true := by decide +kernel
private theorem slices12 (a : Nat) (bound : a≤5) : sliceOK 12 [a] a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact single12v0
  · exact single12v1
  · exact single12v2
  · exact single12v3
  · exact single12v4
  · exact single12v5

private theorem single14v1 : sliceOK 14 [1] 1=true := by decide +kernel
private theorem single14v2 : sliceOK 14 [2] 2=true := by decide +kernel
private theorem single14v3 : sliceOK 14 [3] 3=true := by decide +kernel
private theorem single14v4 : sliceOK 14 [4] 4=true := by decide +kernel
private theorem single14v5 : sliceOK 14 [5] 5=true := by decide +kernel
private theorem single14v6 : sliceOK 14 [6] 6=true := by decide +kernel
private theorem slices14 (a : Nat) (bound : a≤6) : sliceOK 14 [a] a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single14v0
  · exact single14v1
  · exact single14v2
  · exact single14v3
  · exact single14v4
  · exact single14v5
  · exact single14v6

private theorem single15v1 : sliceOK 15 [1] 1=true := by decide +kernel
private theorem single15v2 : sliceOK 15 [2] 2=true := by decide +kernel
private theorem single15v3 : sliceOK 15 [3] 3=true := by decide +kernel
private theorem single15v4 : sliceOK 15 [4] 4=true := by decide +kernel
private theorem single15v5 : sliceOK 15 [5] 5=true := by decide +kernel
private theorem single15v6 : sliceOK 15 [6] 6=true := by decide +kernel
private theorem slices15 (a : Nat) (bound : a≤6) : sliceOK 15 [a] a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single15v0
  · exact single15v1
  · exact single15v2
  · exact single15v3
  · exact single15v4
  · exact single15v5
  · exact single15v6

private theorem slice16Zero0 : sliceOK 16 [0,0] 0=true := by decide +kernel
private theorem slice16Zero1 : sliceOK 16 [0,1] 1=true := by decide +kernel
private theorem slice16Zero2 : sliceOK 16 [0,2] 2=true := by decide +kernel
private theorem slice16Zero3 : sliceOK 16 [0,3] 3=true := by decide +kernel
private theorem slice16Zero4 : sliceOK 16 [0,4] 4=true := by decide +kernel
private theorem slice16Zero5 : sliceOK 16 [0,5] 5=true := by decide +kernel
private theorem slice16Zero6 : sliceOK 16 [0,6] 6=true := by decide +kernel

private theorem single16v0 : sliceOK 16 [0] 0=true := by
  apply combine (by decide)
  intro b bound
  change b≤6 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice16Zero0
  · exact slice16Zero1
  · exact slice16Zero2
  · exact slice16Zero3
  · exact slice16Zero4
  · exact slice16Zero5
  · exact slice16Zero6

private theorem single16v1 : sliceOK 16 [1] 1=true := by decide +kernel
private theorem single16v2 : sliceOK 16 [2] 2=true := by decide +kernel
private theorem single16v3 : sliceOK 16 [3] 3=true := by decide +kernel
private theorem single16v4 : sliceOK 16 [4] 4=true := by decide +kernel
private theorem single16v5 : sliceOK 16 [5] 5=true := by decide +kernel
private theorem single16v6 : sliceOK 16 [6] 6=true := by decide +kernel
private theorem slices16 (a : Nat) (bound : a≤6) : sliceOK 16 [a] a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single16v0
  · exact single16v1
  · exact single16v2
  · exact single16v3
  · exact single16v4
  · exact single16v5
  · exact single16v6

private theorem slice17Zero0 : sliceOK 17 [0,0] 0=true := by decide +kernel
private theorem slice17Zero1 : sliceOK 17 [0,1] 1=true := by decide +kernel
private theorem slice17Zero2 : sliceOK 17 [0,2] 2=true := by decide +kernel
private theorem slice17Zero3 : sliceOK 17 [0,3] 3=true := by decide +kernel
private theorem slice17Zero4 : sliceOK 17 [0,4] 4=true := by decide +kernel
private theorem slice17Zero5 : sliceOK 17 [0,5] 5=true := by decide +kernel
private theorem slice17Zero6 : sliceOK 17 [0,6] 6=true := by decide +kernel
private theorem slice17Zero7 : sliceOK 17 [0,7] 7=true := by decide +kernel

private theorem single17v0 : sliceOK 17 [0] 0=true := by
  apply combine (by decide)
  intro b bound
  change b≤7 at bound
  have choices : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice17Zero0
  · exact slice17Zero1
  · exact slice17Zero2
  · exact slice17Zero3
  · exact slice17Zero4
  · exact slice17Zero5
  · exact slice17Zero6
  · exact slice17Zero7

private theorem single17v1 : sliceOK 17 [1] 1=true := by decide +kernel
private theorem single17v2 : sliceOK 17 [2] 2=true := by decide +kernel
private theorem single17v3 : sliceOK 17 [3] 3=true := by decide +kernel
private theorem single17v4 : sliceOK 17 [4] 4=true := by decide +kernel
private theorem single17v5 : sliceOK 17 [5] 5=true := by decide +kernel
private theorem single17v6 : sliceOK 17 [6] 6=true := by decide +kernel
private theorem single17v7 : sliceOK 17 [7] 7=true := by decide +kernel
private theorem slices17 (a : Nat) (bound : a≤7) : sliceOK 17 [a] a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single17v0
  · exact single17v1
  · exact single17v2
  · exact single17v3
  · exact single17v4
  · exact single17v5
  · exact single17v6
  · exact single17v7

private theorem single18v0 : sliceOK 18 [0] 0=true := by decide +kernel
private theorem single18v1 : sliceOK 18 [1] 1=true := by decide +kernel
private theorem single18v2 : sliceOK 18 [2] 2=true := by decide +kernel
private theorem single18v3 : sliceOK 18 [3] 3=true := by decide +kernel
private theorem single18v4 : sliceOK 18 [4] 4=true := by decide +kernel
private theorem single18v5 : sliceOK 18 [5] 5=true := by decide +kernel
private theorem single18v6 : sliceOK 18 [6] 6=true := by decide +kernel
private theorem slices18 (a : Nat) (bound : a≤6) : sliceOK 18 [a] a=true := by
  have cases : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact single18v0
  · exact single18v1
  · exact single18v2
  · exact single18v3
  · exact single18v4
  · exact single18v5
  · exact single18v6

private theorem full13 : sliceOK 13 [] 0=true := by decide +kernel

private theorem full19 : sliceOK 19 [] 0=true := by decide +kernel

private theorem full20 : sliceOK 20 [] 0=true := by decide +kernel

private theorem full21 : sliceOK 21 [] 0=true := by decide +kernel

private theorem full22 : sliceOK 22 [] 0=true := by decide +kernel

private theorem full23 : sliceOK 23 [] 0=true := by decide +kernel

private theorem full24 : sliceOK 24 [] 0=true := by decide +kernel

private theorem useSlices {m : Nat} (hi : m≤24)
    (known : ∀ a,a≤outlet m → sliceOK m [a] a=true) {xs : List Nat}
    (inRows : xs∈catalogue (outlet m) (25-m) 0) : charge m xs<120 := by
  have split : 25-m=25-m-1+1 := by omega
  rw [split,catalogue] at inRows
  obtain ⟨a,entry,hit⟩ := List.mem_flatMap.mp inRows
  obtain ⟨rest,sequence,rfl⟩ := List.mem_map.mp hit
  have cap : a≤outlet m := by
    have lt := List.mem_range.mp (List.mem_filter.mp entry).1
    omega
  exact of_decide_eq_true (List.all_eq_true.mp (known a cap) rest sequence)

theorem bound {m : Nat} (lo : 12≤m) (hi : m≤24)
    {xs : List Nat} (h : xs∈catalogue (outlet m) (25-m) 0) : charge m xs<120 := by
  have which : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨
      m=21 ∨ m=22 ∨ m=23 ∨ m=24 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact useSlices hi slices12 h
  · exact of_decide_eq_true (List.all_eq_true.mp full13 xs h)
  · exact useSlices hi slices14 h
  · exact useSlices hi slices15 h
  · exact useSlices hi slices16 h
  · exact useSlices hi slices17 h
  · exact useSlices hi slices18 h
  · exact of_decide_eq_true (List.all_eq_true.mp full19 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full20 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full21 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full22 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp full23 xs h)
  exact of_decide_eq_true (List.all_eq_true.mp full24 xs h)

end Erdos556External.C8Order25Profiles
