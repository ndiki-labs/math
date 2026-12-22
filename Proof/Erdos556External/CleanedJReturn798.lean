module
import all Erdos556External.LowCaps798
import all Erdos556.ReturnFactories798

/-! Private #556, Christian Hissibini.
Connect the newly proved low-family caps to the actual return factory
via J. The two sides are recovered exactly as filters of their full cut.
No cap or ready return is a premise. The cleaned-side/clique and cut-order
premises remain explicit, and producing long paths still requires FLPS.
-/
namespace Erdos556External.CleanedJReturn798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 JWitnessRecruitment798
open SourceParityAttachments798

def isLeft {N : Nat} (sides : Fin 2 → List (Fin N)) (x : Fin N) : Bool := decide (x ∈ sides 0)
def isRight {N : Nat} (sides : Fin 2 → List (Fin N)) (x : Fin N) : Bool := decide (x ∈ sides 1)

theorem actual_side_filters {N : Nat} (sides : Fin 2 → List (Fin N))
    (apart : Disjoint (sides 0) (sides 1)) :
    (sides 0++sides 1).filter (isLeft sides)=sides 0 ∧
      (sides 0++sides 1).filter (isRight sides)=sides 1 := by
  have ss : (sides 0).filter (isLeft sides)=sides 0 := List.filter_eq_self.mpr
    (fun x hx => by simp [isLeft,hx])
  have tt : (sides 1).filter (isRight sides)=sides 1 := List.filter_eq_self.mpr
    (fun x hx => by simp [isRight,hx])
  have st : (sides 0).filter (isRight sides)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have notRight : x ∉ sides 1 := fun ht => apart x hx x ht rfl
    simp [isRight,notRight]
  have ts : (sides 1).filter (isLeft sides)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have notLeft : x ∉ sides 0 := fun hs => apart x hs x hx rfl
    simp [isLeft,notLeft]
  simp only [List.filter_append,ss,tt,st,ts,List.append_nil,List.nil_append,and_self]

theorem prepare_from_cleaned_J {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (witnessDistinct : witnesses.Nodup)
    (apart : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ witnesses,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ witnesses,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (many : 2*witnessOrder m-1 ≤ witnesses.length) :
    ∃ (chosen : Fin 3) (W : Fin (witnessOrder m) → Fin N) (banned reserve : List (Fin N)),
      (chosen=red ∨ chosen=green) ∧ Function.Injective W ∧ (∀ j,W j ∈ witnesses) ∧
      banned.Nodup ∧ banned.length ≤ 134 ∧ reserve.Nodup ∧
      reserve ⊆ freePool (sides 0++sides 1) banned (isLeft sides) ∧
      (DistinctRepresentatives.available (freePool (sides 0++sides 1) banned (isLeft sides)) reserve).length=freeOrder m ∧
      ReturnFactories798.Ready m colour chosen W
        (DistinctRepresentatives.available (freePool (sides 0++sides 1) banned (isLeft sides)) reserve) := by
  obtain ⟨capR,capG⟩ := LowCaps798.both_low_family_caps lower upper sides witnesses sidesDistinct apart sideSizes
    cutUpper colour symmetric red green different outside palette cutPalette cliqueBound cycleFree
  have filters := actual_side_filters sides apart
  apply ReturnFactories798.prepare_from_J m lower upper (sides 0++sides 1) witnesses
    (List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,apart⟩) witnessDistinct colour symmetric red green different
    ?_ ?_ (isLeft sides) (isRight sides) ?_ ?_ ?_ ?_ capR capG many
  · intro w hw x hx
    rw [symmetric w x]
    rcases List.mem_append.mp hx with s | t
    · exact cutPalette 0 x s w hw
    · exact cutPalette 1 x t w hw
  · intro x hx w hw
    rcases List.mem_append.mp hx with s | t
    · exact (outside 0 w hw x s).symm
    · exact (outside 1 w hw x t).symm
  · intro x hx
    rcases List.mem_append.mp hx with s | t
    · simp [isLeft,isRight,s]
    · simp [isLeft,isRight,t]
  · intro x _ left
    have inLeft : x ∈ sides 0 := of_decide_eq_true left
    have notRight : x ∉ sides 1 := fun h => apart x inLeft x h rfl
    simp [isRight,notRight]
  · rw [filters.1]
    exact sideSizes 0
  · rw [filters.2]
    exact sideSizes 1

#check actual_side_filters
#print axioms actual_side_filters
#check prepare_from_cleaned_J
#print axioms prepare_from_cleaned_J

end Erdos556External.CleanedJReturn798
