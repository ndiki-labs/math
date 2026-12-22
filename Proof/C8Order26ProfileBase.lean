module
import all C8Order26Contacts
import all C8Order26Wedges
import all C8ExteriorCapSeventeen

/-! Christian Hissibini, private. Exterior and anchored-rim charges at order 26. -/
namespace Erdos556External.C8Order26Profiles
open C8ExteriorProfile C8Order26Contacts C8Order26Wedges
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def plainCap (m : Nat) : Nat :=
  if m=25 then 114 else C8Order25Profiles.plainCap m

def extra (m : Nat) : List (Nat × Nat) :=
  if m=14 then [(6,32)] else if m=16 then [(5,44)]
  else if m=17 then [(4,63),(6,51)] else if m=19 then [(5,67),(6,60)]
  else if m=20 then [(6,71)] else if m=21 then [(7,78)]
  else if m=22 then [(7,87)] else if m=25 then [(10,113)] else []

def entryFee (m : Nat) (xs : List Nat) (spec : Nat × Nat) : Nat :=
  if xs.any (fun v=>decide (spec.1≤v)) then spec.2 else plainCap m

def rimFee (m : Nat) (xs : List Nat) : Nat :=
  (((extra m)++C8Order25Profiles.anchorSpecs m).map (entryFee m xs)).foldr min (plainCap m)

def ordinaryExterior (m : Nat) (xs : List Nat) : Nat :=
  min (min (C8ExteriorCapSeventeen.cap xs.length) (edgeBudget m xs))
    (highCap xs.length (xs.countP (fun v=>decide (level m≤v))))

def exterior (m : Nat) (xs : List Nat) : Nat :=
  if m=17 ∧ xs.all (· == 5)=true then min (ordinaryExterior m xs) 13 else ordinaryExterior m xs

def charge (m : Nat) (xs : List Nat) : Nat :=
  rimFee m xs+xs.sum+exterior m xs

def sliceOK (m : Nat) (first : List Nat) (low : Nat) : Bool :=
  (catalogue (outlet m) (26-m-first.length) low).all (fun rest=>decide (charge m (first++rest)<124))

theorem split_slice {m : Nat} (first : List Nat) (low : Nat) (more : first.length<26-m)
    (verify : ∀ a,low ≤ a → a≤outlet m → sliceOK m (first++[a]) a=true) :
    sliceOK m first low=true := by
  let remaining := 26-m-first.length-1
  have length : 26-m-first.length=remaining+1 := by omega
  apply List.all_eq_true.mpr
  intro xs member
  change xs∈catalogue (outlet m) (26-m-first.length) low at member
  rw [length,catalogue] at member
  obtain ⟨a,allowed,further⟩ := List.mem_flatMap.mp member
  obtain ⟨tail,inTail,rfl⟩ := List.mem_map.mp further
  have smaller := List.mem_filter.mp allowed
  have aLo : low ≤ a := of_decide_eq_true smaller.2
  have aHi : a≤outlet m := by have strict := List.mem_range.mp smaller.1;omega
  have restLen : 26-m-(first++[a]).length=remaining := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    unfold remaining
    omega
  have known := List.all_eq_true.mp (verify a aLo aHi) tail (restLen.symm ▸ inTail)
  simpa only [List.append_assoc,List.singleton_append] using known

end Erdos556External.C8Order26Profiles
