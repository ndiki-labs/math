module
import all Erdos556External.CliqueInsertion

/-! Private #556, Christian Hissibini.
From the constructed clique insertion, recruit the actual low-red exterior
family of the source large-clique argument. No high-family cardinality cap
or complementary green degrees is supplied as an assumption.
-/
namespace Erdos556External.CliqueInsertionCaps

open Erdos556 CommonNeighbourPools

def high {N : Nat} (vertices candidates : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3) (t : Nat) :=
  candidates.filter (fun w => decide (2*t ≤ (neighbours vertices colour c w).length))

theorem high_count_lt {N t : Nat} (positive : 0 < t)
    (vertices candidates : List (Fin N)) (distinct : vertices.Nodup) (candidatesDistinct : candidates.Nodup)
    (room : 2*t ≤ vertices.length) (outside : ∀ w ∈ candidates,∀ x ∈ vertices,w ≠ x)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=c)
    (cycleFree : ¬ MonochromaticCycle (vertices.length+t) colour) :
    (high vertices candidates colour c t).length < t := by
  apply Nat.lt_of_not_ge
  intro many
  let chosen := (high vertices candidates colour c t).take t
  have chosenSize : chosen.length=t := by simp only [chosen,List.length_take,Nat.min_eq_left many]
  have fullDistinct : (high vertices candidates colour c t).Nodup := candidatesDistinct.filter _
  have chosenDistinct : chosen.Nodup := fullDistinct.take
  let W := fun j : Fin t => chosen[j.val]'(by omega)
  have injective : Function.Injective W := by
    intro i j equal
    exact Fin.ext (chosenDistinct.eq_of_getElem_eq (by omega) (by omega) equal)
  have member : ∀ j,W j ∈ high vertices candidates colour c t :=
    fun j => List.mem_of_mem_take (List.getElem_mem (by omega : j.val < chosen.length))
  have candidate : ∀ j,W j ∈ candidates := fun j => (List.mem_filter.mp (member j)).1
  have degrees : ∀ j,2*t ≤ (neighbours vertices colour c (W j)).length :=
    fun j => of_decide_eq_true (List.mem_filter.mp (member j)).2
  exact cycleFree (CliqueInsertion.insert_cycle positive vertices distinct room W injective
    (fun j => outside (W j) (candidate j)) colour symmetric c clique degrees)

theorem two_colour_degrees {N : Nat} (vertices : List (Fin N)) (colour : EdgeColouring N)
    (red green : Fin 3) (different : red ≠ green) (w : Fin N)
    (palette : ∀ x ∈ vertices,colour w x=red ∨ colour w x=green) :
    (neighbours vertices colour red w).length+(neighbours vertices colour green w).length=vertices.length := by
  induction vertices with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => palette y (List.mem_cons_of_mem x hy))
    rcases palette x (by simp) with r | g
    · have notG : colour w x ≠ green := fun eq => different (r.symm.trans eq)
      simp [neighbours,r,notG,different,different.symm] at *
      omega
    · have notR : colour w x ≠ red := fun eq => different (eq.symm.trans g)
      simp [neighbours,g,notR,different,different.symm] at *
      omega

theorem actual_low_family {N t : Nat} (positive : 0 < t)
    (vertices candidates : List (Fin N)) (distinct : vertices.Nodup) (candidatesDistinct : candidates.Nodup)
    (room : 2*t ≤ vertices.length) (outside : ∀ w ∈ candidates,∀ x ∈ vertices,w ≠ x)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (palette : ∀ w ∈ candidates,∀ x ∈ vertices,colour w x=red ∨ colour w x=green)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=red)
    (cycleFree : ¬ MonochromaticCycle (vertices.length+t) colour) :
    ∃ low : List (Fin N),low.Nodup ∧ low ⊆ candidates ∧ candidates.length ≤ low.length+(t-1) ∧
      (∀ w ∈ low,(neighbours vertices colour red w).length ≤ 2*t-1) ∧
      (∀ w ∈ low,vertices.length ≤ (neighbours vertices colour green w).length+(2*t-1)) ∧
      ∀ w ∈ low,∀ z ∈ low,vertices.length ≤ (common vertices colour green w z).length+(4*t-2) := by
  have few := high_count_lt positive vertices candidates distinct candidatesDistinct room outside
    colour symmetric red clique cycleFree
  let low := DistinctRepresentatives.available candidates (high vertices candidates colour red t)
  have info : ∀ w,w ∈ low ↔ w ∈ candidates ∧ w ∉ high vertices candidates colour red t :=
    fun w => DistinctRepresentatives.mem_available w candidates _
  have redBound : ∀ w ∈ low,(neighbours vertices colour red w).length ≤ 2*t-1 := by
    intro w hw
    have facts := (info w).mp hw
    have notHigh : ¬ 2*t ≤ (neighbours vertices colour red w).length := by
      intro many
      exact facts.2 (List.mem_filter.mpr ⟨facts.1,decide_eq_true many⟩)
    omega
  have greenBound : ∀ w ∈ low,vertices.length ≤ (neighbours vertices colour green w).length+(2*t-1) := by
    intro w hw
    have counts := two_colour_degrees vertices colour red green different w (palette w ((info w).mp hw).1)
    have bound := redBound w hw
    omega
  have removed := DistinctRepresentatives.available_budget candidates (high vertices candidates colour red t) candidatesDistinct
  change candidates.length ≤ low.length+(high vertices candidates colour red t).length at removed
  refine ⟨low,candidatesDistinct.filter _,fun w hw => ((info w).mp hw).1,by omega,redBound,greenBound,?_⟩
  intro w hw z hz
  have first := greenBound w hw
  have second := greenBound z hz
  have intersection := degree_intersection vertices colour green w z
  omega

#check high_count_lt
#print axioms high_count_lt
#check two_colour_degrees
#print axioms two_colour_degrees
#check actual_low_family
#print axioms actual_low_family

end Erdos556External.CliqueInsertionCaps
