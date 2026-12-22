module
import all C8Order27Contacts
import all C8ExteriorProfileCuts
import all C8Order27MarkedBudget
import all C8ProfileCostChecks

/-! Christian Hissibini, private. Exterior and anchored-rim charges at order 27. -/
namespace Erdos556External.C8Order27Profiles
open C8ExteriorProfile C8Order26Wedges C8Order27Contacts
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def plainCap (m : Nat) : Nat :=
  if m=17 then 54 else if m=19 then 62 else if m=20 then 69
  else if m=21 then 73 else if m=22 then 82 else if m=23 then 91 else if m=24 then 97
  else if m=25 then 107 else if m=26 then 115 else C8Order26Profiles.plainCap m

def extra (m : Nat) : List (Nat × Nat) := if m=14 then [(5,31)] else if m=17 then [(7,50)] else []

def anchors (m : Nat) : List (Nat × Nat) :=
  extra m++C8Order26Profiles.extra m++C8Order25Profiles.anchorSpecs m

def entryFee (m : Nat) (xs : List Nat) (spec : Nat × Nat) : Nat :=
  if xs.any (fun v=>decide (spec.1≤v)) then spec.2 else plainCap m

def rimFee (m : Nat) (xs : List Nat) : Nat := ((anchors m).map (entryFee m xs)).foldr min (plainCap m)

def trimSpec (m : Nat) : List Nat :=
  (if m=14 then [3] else if m=17 then [4] else if m=20 then [5] else []).map Nat.succ

theorem trimSpec_positive {m k : Nat} (mem : k∈trimSpec m) : 1≤k := by
  unfold trimSpec at mem
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.succ_pos v

def baseExterior (xs : List Nat) : Nat := C8ExteriorCapSeventeen.cap xs.length

def markedExterior (m : Nat) (xs : List Nat) : Nat :=
  C8ExteriorCapSeventeen.cap (xs.length+1) -
    xs.countP (fun v=>decide (C8Order27MarkedBudget.level m≤v))

def wedgeExterior (m : Nat) (xs : List Nat) : Nat :=
  highCap xs.length (xs.countP (fun v=>decide (C8Order26Wedges.level m≤v)))

def parts (m : Nat) (xs : List Nat) : List Nat :=
  markedExterior m xs::wedgeExterior m xs::edgeBudget m xs::
    (trimSpec m).map (fun k=>C8ExteriorProfileCuts.fee m k xs)

def exterior (m : Nat) (xs : List Nat) : Nat := (parts m xs).foldr min (baseExterior xs)

def charge (m : Nat) (xs : List Nat) : Nat := rimFee m xs+xs.sum+exterior m xs

def rowOK (m : Nat) (xs : List Nat) : Bool :=
  C8ProfileCostChecks.test (rimFee m xs+xs.sum) 128 (baseExterior xs) (parts m xs)

theorem row_sound {m : Nat} {xs : List Nat} (check : rowOK m xs=true) : charge m xs<128 :=
  C8ProfileCostChecks.sound _ _ _ _ check

def sliceOK (m : Nat) (first : List Nat) (low : Nat) : Bool :=
  (catalogue (outlet m) (27-m-first.length) low).all (fun rest=>rowOK m (first++rest))

theorem split_slice {m : Nat} (first : List Nat) (low : Nat) (more : first.length<27-m)
    (verify : ∀ a,low ≤ a → a≤outlet m → sliceOK m (first++[a]) a=true) :
    sliceOK m first low=true := by
  let remaining := 27-m-first.length-1
  have length : 27-m-first.length=remaining+1 := by omega
  apply List.all_eq_true.mpr
  intro xs member
  change xs∈catalogue (outlet m) (27-m-first.length) low at member
  rw [length,catalogue] at member
  obtain ⟨a,allowed,further⟩ := List.mem_flatMap.mp member
  obtain ⟨tail,inTail,rfl⟩ := List.mem_map.mp further
  have smaller := List.mem_filter.mp allowed
  have aLo : low ≤ a := of_decide_eq_true smaller.2
  have aHi : a≤outlet m := by have strict := List.mem_range.mp smaller.1;omega
  have restLen : 27-m-(first++[a]).length=remaining := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    unfold remaining
    omega
  have known := List.all_eq_true.mp (verify a aLo aHi) tail (restLen.symm ▸ inTail)
  simpa only [List.append_assoc,List.singleton_append] using known

end Erdos556External.C8Order27Profiles
