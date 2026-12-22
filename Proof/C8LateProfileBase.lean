module
import all C8LateContacts
import all C8LateMarkedBudget
import all C8ExteriorProfileCuts
import all C8Order27ProfileBase

/-! Christian Hissibini, private. Exterior profile certificates for orders 28 and 29. -/
namespace Erdos556External.C8LateProfiles
open C8ExteriorProfile C8Order26Wedges C8LateContacts
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def plainCap (m : Nat) : Nat :=
  if m=14 then 38 else
  if m=15 then 43 else
  if m=16 then 47 else
  if m=18 then 61 else
  if m=20 then 66 else
  if m=21 then 71 else
  if m=22 then 74 else
  if m=23 then 85 else
  if m=24 then 92 else
  if m=25 then 101 else
  if m=26 then 107 else
  if m=27 then 115 else
  if m=28 then 123 else
  C8Order27Profiles.plainCap m

def additional28 (m : Nat) : List (Nat × Nat) :=
  if m=12 then [(5,16)] else
  if m=13 then [(3,31),(4,18)] else
  if m=14 then [(4,32),(5,29),(6,25)] else
  if m=15 then [(6,27)] else
  if m=16 then [(5,32)] else
  if m=17 then [(5,43)] else
  if m=19 then [(7,42)] else
  if m=20 then [(7,54)] else
  if m=21 then [(8,58)] else
  if m=22 then [(7,72)] else
  if m=24 then [(10,91)] else
  []

def additional29 (m : Nat) : List (Nat × Nat) :=
  if m=12 then [(3,22)] else
  if m=13 then [(3,31),(4,18)] else
  if m=14 then [(3,35),(4,32)] else
  if m=15 then [(4,37),(5,31),(6,27)] else
  if m=16 then [(5,32)] else
  if m=17 then [(4,49),(5,43),(6,38)] else
  if m=18 then [(4,57),(5,49)] else
  if m=19 then [(6,56),(7,42)] else
  if m=20 then [(6,53)] else
  if m=21 then [(7,47)] else
  if m=22 then [(7,72)] else
  if m=23 then [(6,79)] else
  if m=24 then [(7,85)] else
  if m=25 then [(8,95)] else
  if m=26 then [(10,102)] else
  if m=27 then [(11,113)] else
  []

def extra (n m : Nat) : List (Nat × Nat) := if n=28 then additional28 m else additional29 m

def anchors (n m : Nat) : List (Nat × Nat) := extra n m++C8Order27Profiles.anchors m

def trimSpec (n m : Nat) : List Nat :=
  (if n=28 then
    if m=14 then [2, 3] else
    if m=19 then [5] else
    []
  else
    if m=12 then [1, 2] else
    if m=13 then [2, 3] else
    if m=14 then [2] else
    if m=16 then [3, 4] else
    if m=17 then [4] else
    if m=19 then [5] else
    if m=22 then [6] else
    if m=23 then [6] else
    []).map Nat.succ
theorem trim_positive {n m k : Nat} (mem : k∈trimSpec n m) : 1≤k := by
  unfold trimSpec at mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.succ_pos x

def forcedPair (n m : Nat) : Bool := (n==29) && (m==12 || m==14)

def permitted (n m : Nat) (row : List Nat) : Prop :=
  forcedPair n m=true → row.countP (fun v=>decide (4≤v))≤1

instance (n m : Nat) (row : List Nat) : Decidable (permitted n m row) := by
  unfold permitted
  infer_instance

def entryFee (m : Nat) (xs : List Nat) (spec : Nat × Nat) : Nat :=
  if xs.any (fun v=>decide (spec.1≤v)) then spec.2 else plainCap m

def rimFee (n m : Nat) (xs : List Nat) : Nat :=
  ((anchors n m).map (entryFee m xs)).foldr min (plainCap m)

def baseExterior (xs : List Nat) : Nat := C8ExteriorCapSeventeen.cap xs.length

def markedExterior (m : Nat) (xs : List Nat) : Nat :=
  C8ExteriorCapEighteen.cap (xs.length+1) -
    xs.countP (fun v=>decide (C8LateMarkedBudget.level m≤v))

def wedgeExterior (m : Nat) (xs : List Nat) : Nat :=
  highCap xs.length (xs.countP (fun v=>decide (C8Order26Wedges.level m≤v)))

def parts (n m : Nat) (xs : List Nat) : List Nat :=
  markedExterior m xs::wedgeExterior m xs::edgeBudget m xs::
    (trimSpec n m).map (fun k=>C8ExteriorProfileCuts.fee m k xs)

def exterior (n m : Nat) (xs : List Nat) : Nat := (parts n m xs).foldr min (baseExterior xs)

def charge (n m : Nat) (xs : List Nat) : Nat := rimFee n m xs+xs.sum+exterior n m xs

def rowOK (n m : Nat) (xs : List Nat) : Bool :=
  if permitted n m xs then
    C8ProfileCostChecks.test (rimFee n m xs+xs.sum) (4*n+20) (baseExterior xs) (parts n m xs)
  else true

theorem row_sound {n m : Nat} {xs : List Nat} (check : rowOK n m xs=true) (permit : permitted n m xs) :
    charge n m xs<4*n+20 := by
  simp only [rowOK,if_pos permit] at check
  exact C8ProfileCostChecks.sound _ _ _ _ check

def sliceOK (n m : Nat) (first : List Nat) (low : Nat) : Bool :=
  (catalogue (outlet m) (n-m-first.length) low).all (fun rest=>rowOK n m (first++rest))

theorem split_slice {n m : Nat} (first : List Nat) (low : Nat) (more : first.length<n-m)
    (verify : ∀ a,low ≤ a → a≤outlet m → sliceOK n m (first++[a]) a=true) :
    sliceOK n m first low=true := by
  let remaining := n-m-first.length-1
  have length : n-m-first.length=remaining+1 := by omega
  apply List.all_eq_true.mpr
  intro xs member
  change xs∈catalogue (outlet m) (n-m-first.length) low at member
  rw [length,catalogue] at member
  obtain ⟨a,allowed,further⟩ := List.mem_flatMap.mp member
  obtain ⟨tail,inTail,rfl⟩ := List.mem_map.mp further
  have smaller := List.mem_filter.mp allowed
  have aLo : low ≤ a := of_decide_eq_true smaller.2
  have aHi : a≤outlet m := by have strict := List.mem_range.mp smaller.1;omega
  have restLen : n-m-(first++[a]).length=remaining := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    unfold remaining
    omega
  have known := List.all_eq_true.mp (verify a aLo aHi) tail (restLen.symm ▸ inTail)
  simpa only [List.append_assoc,List.singleton_append] using known

end Erdos556External.C8LateProfiles
