module
import all Erdos556External.BipartiteLayers
import all Erdos556.BlueCleaning
import all Erdos556.DistinctRepresentatives

/-! Private #556, Christian Hissibini.
r85 manuscript "The return through J" and IMPAIRS-TRANSPORT-STABLES.md.
Supply the long paths required by the already checked one-blue-anchor
lemma from the actual transported path family. Deletion is an actual
list filter, with loss at most one and no remaining blue edge to J.
Dense J, simple attachments and the initial/layer path data remain inputs.
-/
namespace Erdos556External.LayerBlueAnchor

open Erdos556 OddWindows LayerRoutes BipartiteLayerTransport

def side {N : Nat} (sides : Bool → List (Fin N)) (x : Fin N) : Bool :=
  decide (x ∈ sides true)

theorem side_member {N : Nat} (sides : Bool → List (Fin N)) (x : Fin N)
    (member : x ∈ pool sides) : x ∈ sides (side sides x) := by
  by_cases right : x ∈ sides true
  · simpa [side,right] using right
  · have left := (List.mem_append.mp member).resolve_right right
    simpa [side,right] using left

def route_anchored {N s q : Nat} (positive : 0 < q)
    {colour : EdgeColouring N} {c : Fin 3} {pool : List (Fin N)} {a b : Fin N}
    (route : Route (fun x y => colour x y=c) pool (q-1) a b)
    (label : Fin s → Fin N) (outside : ∀ x ∈ pool,∀ j,x ≠ label j) :
    BlueCleaning.AnchoredPath colour c label q a b := by
  let path : Path (fun x y => colour x y=c) q := {
    vertex := fun i => route.path.vertex ⟨i.val,by omega⟩
    injective := by
      intro i j equal
      exact Fin.ext (congrArg (fun k : Fin (q-1+1) => k.val) (route.path.injective equal))
    step := by
      intro i
      exact route.path.step ⟨i.val,by omega⟩ }
  exact ⟨positive,path,route.starts,route.ends,fun i j => outside _ (route.inside _) j⟩

theorem anchored_route_exists {N s q : Nat} (positive : 0 < q)
    {colour : EdgeColouring N} {c : Fin 3} {pool : List (Fin N)} {a b : Fin N}
    (route : Route (fun x y => colour x y=c) pool (q-1) a b)
    (label : Fin s → Fin N) (outside : ∀ x ∈ pool,∀ j,x ≠ label j) :
    Nonempty (BlueCleaning.AnchoredPath colour c label q a b) :=
  ⟨route_anchored positive route label outside⟩

theorem one_touched_anchor {N s d m lower upper : Nat} (three : 3 ≤ m)
    (colour : EdgeColouring N) (symmetricColour : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (sides : Bool → List (Fin N))
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-4) (high : 2*m-3 ≤ upper)
    (label : Fin s → Fin N) (injective : Function.Injective label)
    (outside : ∀ x ∈ pool sides,∀ j,x ≠ label j)
    (edge : Fin s → Fin s → Prop)
    (symmetric : ∀ {u v},edge u v → edge v u) (loopless : ∀ x,¬ edge x x)
    (coloured : ∀ u v,edge u v → colour (label u) (label v)=blue)
    (minimum : ∀ u,d ≤ (DenseCorePaths.neighbours edge u).length)
    (dense : s+2 < 2*d)
    (simpleAttachments : ∀ w a b,a ∈ pool sides → b ∈ pool sides →
      colour (label w) a=blue → colour (label w) b=blue → a=b)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ a ∈ pool sides,∀ b ∈ pool sides,
      (∃ u,colour (label u) a=blue) → (∃ v,colour (label v) b=blue) → a=b := by
  have samePaths : ∀ a b,a ∈ pool sides → b ∈ pool sides → a ≠ b → side sides a=side sides b →
      Nonempty (BlueCleaning.AnchoredPath colour blue label (2*m-3) a b) := by
    intro a b ha hb different same
    have aIn := side_member sides a ha
    have bIn := side_member sides b hb
    rw [← same] at bIn
    obtain ⟨route⟩ := paths _ _ a aIn b bIn different (2*m-4) low (by omega)
      (by simp [parity]; omega)
    exact ⟨route_anchored (by omega) (by simpa only [show 2*m-3-1=2*m-4 by omega] using route)
      label outside⟩
  have crossPaths : ∀ a b,a ∈ pool sides → b ∈ pool sides → a ≠ b → side sides a ≠ side sides b →
      Nonempty (BlueCleaning.AnchoredPath colour blue label (2*m-2) a b) := by
    intro a b ha hb different apart
    obtain ⟨route⟩ := paths _ _ a (side_member sides a ha) b (side_member sides b hb)
      different (2*m-3) (by omega) high (by simp [parity,apart]; omega)
    exact ⟨route_anchored (by omega) (by simpa only [show 2*m-2-1=2*m-3 by omega] using route)
      label outside⟩
  intro a ha b hb
  exact BlueCleaning.atMostOneTouchedAnchor colour blue symmetricColour label injective edge
    symmetric loopless coloured minimum dense (by omega) (fun x => x ∈ pool sides) (side sides)
    simpleAttachments samePaths crossPaths cycleFree a b ha hb

theorem delete_touched_anchor {N s : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (label : Fin s → Fin N) (colour : EdgeColouring N) (blue : Fin 3)
    (unique : ∀ a ∈ vertices,∀ b ∈ vertices,
      (∃ u,colour (label u) a=blue) → (∃ v,colour (label v) b=blue) → a=b) :
    ∃ banned clean : List (Fin N),banned.Nodup ∧ banned ⊆ vertices ∧ banned.length ≤ 1 ∧
      clean=DistinctRepresentatives.available vertices banned ∧ clean.Nodup ∧ clean ⊆ vertices ∧
      vertices.length ≤ clean.length+1 ∧
      ∀ x ∈ clean,∀ j,colour (label j) x ≠ blue := by
  classical
  by_cases touched : ∃ a ∈ vertices,∃ u,colour (label u) a=blue
  · obtain ⟨a,ha,u,ua⟩ := touched
    let clean := DistinctRepresentatives.available vertices [a]
    have info : ∀ x,x ∈ clean ↔ x ∈ vertices ∧ x ≠ a := by
      intro x
      simp [clean,DistinctRepresentatives.mem_available]
    have bannedSubset : [a] ⊆ vertices := by
      intro x hx
      have same : x=a := by simpa using hx
      exact same.symm ▸ ha
    refine ⟨[a],clean,by simp,bannedSubset,by simp,rfl,
      distinct.filter _,fun x hx => ((info x).mp hx).1,?_,?_⟩
    · have budget := DistinctRepresentatives.available_budget vertices [a] distinct
      simpa only [List.length_singleton] using budget
    · intro x hx j blueEdge
      have facts := (info x).mp hx
      exact facts.2 (unique x facts.1 a ha ⟨j,blueEdge⟩ ⟨u,ua⟩)
  · refine ⟨[],vertices,by simp,by simp,by simp,?_,distinct,fun _ h => h,by omega,?_⟩
    · apply Eq.symm
      apply List.filter_eq_self.mpr
      intro x _
      simp
    · intro x hx j blueEdge
      exact touched ⟨x,hx,j,blueEdge⟩

theorem clean_to_J {N s d m lower upper : Nat} (three : 3 ≤ m)
    (colour : EdgeColouring N) (symmetricColour : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (sides : Bool → List (Fin N)) (distinct : (pool sides).Nodup)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-4) (high : 2*m-3 ≤ upper)
    (label : Fin s → Fin N) (injective : Function.Injective label)
    (outside : ∀ x ∈ pool sides,∀ j,x ≠ label j)
    (edge : Fin s → Fin s → Prop)
    (symmetric : ∀ {u v},edge u v → edge v u) (loopless : ∀ x,¬ edge x x)
    (coloured : ∀ u v,edge u v → colour (label u) (label v)=blue)
    (minimum : ∀ u,d ≤ (DenseCorePaths.neighbours edge u).length)
    (dense : s+2 < 2*d)
    (simpleAttachments : ∀ w a b,a ∈ pool sides → b ∈ pool sides →
      colour (label w) a=blue → colour (label w) b=blue → a=b)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ banned clean : List (Fin N),banned.Nodup ∧ banned ⊆ pool sides ∧ banned.length ≤ 1 ∧
      clean=DistinctRepresentatives.available (pool sides) banned ∧ clean.Nodup ∧ clean ⊆ pool sides ∧
      (pool sides).length ≤ clean.length+1 ∧
      ∀ x ∈ clean,∀ j,colour (label j) x ≠ blue := by
  exact delete_touched_anchor (pool sides) distinct label colour blue
    (one_touched_anchor three colour symmetricColour blue sides paths low high label injective
      outside edge symmetric loopless coloured minimum dense simpleAttachments cycleFree)

#check side_member
#print axioms side_member
#check anchored_route_exists
#print axioms anchored_route_exists
#check one_touched_anchor
#print axioms one_touched_anchor
#check delete_touched_anchor
#print axioms delete_touched_anchor
#check clean_to_J
#print axioms clean_to_J

end Erdos556External.LayerBlueAnchor
