module
import all Erdos556External.BipartiteLayerCleaning
import all Erdos556External.UniformAlternating

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-INDUIT-BIPARTI: anchor representatives and the opposite
side form an actual blue stable set. This begins the recruitment of
the two anchor budgets; actual prescribed paths remain explicit.
WIP, not admitted.
-/
namespace Erdos556External.AnchorRepresentativeIndependence
open Erdos556 LayerRoutes BipartiteLayerTransport
set_option autoImplicit false

theorem distinct_anchors_forbid_exterior_blue_edge {N m lower upper : Nat} (two : 2≤m)
    (sides : Bool → List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower≤2*m-2) (high : 2*m-2≤upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (i : Bool) (a b : Fin N) (aIn : a∈sides i) (bIn : b∈sides i) (anchorsDifferent : a≠b)
    (x y : Fin N) (xOutside : x∉pool sides) (yOutside : y∉pool sides) (different : x≠y)
    (xa : colour x a=blue) (yb : colour y b=blue) : colour x y≠blue := by
  intro xy
  obtain ⟨route⟩ := paths i i a aIn b bIn anchorsDifferent (2*m-2) low high
    (by simp [parity];omega)
  let first := route.append y yOutside ((symmetric b y).trans yb)
  have freshX : x∉y::pool sides := by
    intro member
    rcases List.mem_cons.mp member with same | inside
    · exact different same
    · exact xOutside inside
  let full := first.append x freshX ((symmetric y x).trans xy)
  have closing : colour
      (full.path.vertex ⟨(2*m-2+1+1+1)-1,by omega⟩)
      (full.path.vertex ⟨0,by omega⟩)=blue := by
    have index : (⟨(2*m-2+1+1+1)-1,by omega⟩ : Fin (2*m-2+1+1+1))=
        ⟨2*m-2+1+1,by omega⟩ := Fin.ext (by
          change (2*m-2+1+1+1)-1=2*m-2+1+1
          omega)
    have endpoint := (congrArg full.path.vertex index).trans full.ends
    rw [endpoint,full.starts]
    exact xa
  have cycle := UniformAlternating.close_simple_path colour blue (by omega) full.path closing
  exact cycleFree (by simpa only [show 2*m-2+1+1+1=2*m+1 by omega] using cycle)

private theorem stable_of_separable_attachments {N m lower upper : Nat} (two : 2≤m)
    (sides : Bool → List (Fin N)) (distinct : ∀ i,(sides i).Nodup)
    (apart : ∀ i,∀ a∈sides i,∀ b∈sides (!i),a≠b)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → colour a b≠blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower≤2*m-2) (high : 2*m-1≤upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (side : Bool) (xs : List (Fin N)) (xsDistinct : xs.Nodup)
    (outside : ∀ x∈xs,x∉pool sides)
    (one : ∀ x∈xs,∃ a∈sides side,colour x a=blue)
    (separate : ∀ x∈xs,∀ y∈xs,x≠y →
      ∃ a∈sides side,∃ b∈sides side,a≠b ∧ colour x a=blue ∧ colour y b=blue) :
    (xs++sides (!side)).Nodup ∧
      ∀ x∈xs++sides (!side),∀ y∈xs++sides (!side),x≠y → colour x y≠blue := by
  have sideInPool (i : Bool) (a : Fin N) (inside : a∈sides i) : a∈pool sides := by
    cases i
    · exact List.mem_append_left _ inside
    · exact List.mem_append_right _ inside
  have noCross (x) (xIn : x∈xs) (b) (bIn : b∈sides (!side)) : colour x b≠blue := by
    intro xb
    obtain ⟨a,aIn,xa⟩ := one x xIn
    exact BipartiteLayerCleaning.no_opposite_touches two sides apart colour symmetric blue paths
      (by omega) high cycleFree x (outside x xIn) side a aIn b bIn xa xb
  constructor
  · apply List.nodup_append.mpr
    refine ⟨xsDistinct,distinct _,?_⟩
    intro x xIn y yIn equal
    exact outside x xIn (equal ▸ sideInPool (!side) y yIn)
  · intro x xIn y yIn different edge
    rcases List.mem_append.mp xIn with xOld | xSide <;>
      rcases List.mem_append.mp yIn with yOld | ySide
    · obtain ⟨a,aIn,b,bIn,ab,xa,yb⟩ := separate x xOld y yOld different
      exact distinct_anchors_forbid_exterior_blue_edge two sides colour symmetric blue paths
        low (by omega) cycleFree side a b aIn bIn ab x y (outside x xOld) (outside y yOld)
        different xa yb edge
    · exact noCross x xOld y ySide edge
    · exact noCross y yOld x xSide ((symmetric y x).trans edge)
    · exact independent (!side) x xSide y ySide different edge

theorem anchor_budget_with_multiple_vertices {N m r lower upper cap : Nat} (two : 2≤m)
    (sides : Bool → List (Fin N)) (distinct : ∀ i,(sides i).Nodup)
    (apart : ∀ i,∀ a∈sides i,∀ b∈sides (!i),a≠b)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ a∈sides i,∀ b∈sides i,a≠b → colour a b≠blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower≤2*m-2) (high : 2*m-1≤upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (stableCap : ∀ xs : List (Fin N),xs.Nodup →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y≠blue) → xs.length≤cap)
    (side : Bool) (multiples : List (Fin N)) (multipleDistinct : multiples.Nodup)
    (multipleOutside : ∀ x∈multiples,x∉pool sides)
    (twoAttachments : ∀ x∈multiples,TwoAttachments (fun x y => colour x y=blue) (sides side) x)
    (anchors representatives : Fin r → Fin N) (anchorDistinct : Function.Injective anchors)
    (anchorInside : ∀ i,anchors i∈sides side)
    (representativeOutside : ∀ i,representatives i∉pool sides)
    (attached : ∀ i,colour (representatives i) (anchors i)=blue)
    (simple : ∀ i,∀ a∈pool sides,∀ b∈pool sides,
      colour (representatives i) a=blue → colour (representatives i) b=blue → a=b) :
    multiples.length+r+(sides (!side)).length≤cap := by
  classical
  have sideInPool (i : Bool) (a : Fin N) (inside : a∈sides i) : a∈pool sides := by
    cases i
    · exact List.mem_append_left _ inside
    · exact List.mem_append_right _ inside
  have anchorPool (i) : anchors i∈pool sides := sideInPool side _ (anchorInside i)
  have representativeDistinct : Function.Injective representatives := by
    intro i j equal
    apply anchorDistinct
    apply simple i (anchors i) (anchorPool i) (anchors j) (anchorPool j) (attached i)
    rw [equal]
    exact attached j
  have notMultiple (i) : representatives i∉multiples := by
    intro inside
    obtain ⟨a,aIn,b,bIn,different,xa,xb⟩ := twoAttachments _ inside
    exact different (simple i a (sideInPool side a aIn) b (sideInPool side b bIn) xa xb)
  let reps := (List.finRange r).map representatives
  have repsDistinct : reps.Nodup :=
    (List.nodup_finRange r).map _ (fun _ _ different equal => different (representativeDistinct equal))
  have membership (x) : x∈reps ↔ ∃ i,x=representatives i := by simp [reps,eq_comm]
  have allDistinct : (multiples++reps).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨multipleDistinct,repsDistinct,?_⟩
    intro x xIn y yIn equal
    obtain ⟨i,atRep⟩ := (membership y).mp yIn
    exact notMultiple i ((equal.trans atRep) ▸ xIn)
  have outside : ∀ x∈multiples++reps,x∉pool sides := by
    intro x inside
    rcases List.mem_append.mp inside with multiple | representative
    · exact multipleOutside x multiple
    · obtain ⟨i,rfl⟩ := (membership x).mp representative
      exact representativeOutside i
  have one : ∀ x∈multiples++reps,∃ a∈sides side,colour x a=blue := by
    intro x inside
    rcases List.mem_append.mp inside with multiple | representative
    · obtain ⟨a,aIn,_,_,_,xa,_⟩ := twoAttachments x multiple
      exact ⟨a,aIn,xa⟩
    · obtain ⟨i,rfl⟩ := (membership x).mp representative
      exact ⟨anchors i,anchorInside i,attached i⟩
  have separable : ∀ x∈multiples++reps,∀ y∈multiples++reps,x≠y →
      ∃ a∈sides side,∃ b∈sides side,a≠b ∧ colour x a=blue ∧ colour y b=blue := by
    intro x xIn y yIn different
    rcases List.mem_append.mp xIn with xMultiple | xRep <;>
      rcases List.mem_append.mp yIn with yMultiple | yRep
    · obtain ⟨a,aIn,_,_,_,xa,_⟩ := twoAttachments x xMultiple
      obtain ⟨b,bIn,yb,ba⟩ := choose_attachment_avoiding (twoAttachments y yMultiple) a
      exact ⟨a,aIn,b,bIn,Ne.symm ba,xa,yb⟩
    · obtain ⟨j,rfl⟩ := (membership y).mp yRep
      obtain ⟨a,aIn,xa,ab⟩ := choose_attachment_avoiding (twoAttachments x xMultiple) (anchors j)
      exact ⟨a,aIn,anchors j,anchorInside j,ab,xa,attached j⟩
    · obtain ⟨i,rfl⟩ := (membership x).mp xRep
      obtain ⟨b,bIn,yb,ba⟩ := choose_attachment_avoiding (twoAttachments y yMultiple) (anchors i)
      exact ⟨anchors i,anchorInside i,b,bIn,Ne.symm ba,attached i,yb⟩
    · obtain ⟨i,rfl⟩ := (membership x).mp xRep
      obtain ⟨j,rfl⟩ := (membership y).mp yRep
      exact ⟨anchors i,anchorInside i,anchors j,anchorInside j,
        fun equal => different (congrArg representatives (anchorDistinct equal)),attached i,attached j⟩
  obtain ⟨stableDistinct,stableIndependent⟩ := stable_of_separable_attachments two sides distinct apart
    colour symmetric blue independent paths low high cycleFree side (multiples++reps) allDistinct outside one separable
  have bound := stableCap ((multiples++reps)++sides (!side)) stableDistinct stableIndependent
  simpa only [List.length_append,reps,List.length_map,List.length_finRange] using bound

#check distinct_anchors_forbid_exterior_blue_edge
#print axioms distinct_anchors_forbid_exterior_blue_edge
#check anchor_budget_with_multiple_vertices
#print axioms anchor_budget_with_multiple_vertices
end Erdos556External.AnchorRepresentativeIndependence
