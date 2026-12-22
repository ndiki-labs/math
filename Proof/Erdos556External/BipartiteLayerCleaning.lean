module
import all Erdos556External.BipartiteLayerTransport

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-TRANSPORT-STABLES.md, "Ajout des sommets à attaches multiples".
The cycle contradiction excludes both-side attachments and actual blue
edges between new vertices in one side. Consequently the enlarged sides
are blue independent and disjoint. The original exact path family, its
support, and the real attachments remain explicit inputs, not existence
claims about an arbitrary complete-graph colouring.
-/
namespace Erdos556External.BipartiteLayerCleaning

open Erdos556 OddWindows LayerRoutes BipartiteLayerTransport

private def singleton {V : Type u} (edge : V → V → Prop) (x : V) : Path edge 1 where
  vertex := fun _ => x
  injective := by intro i j _; exact Fin.ext (by omega)
  step := fun i => Fin.elim0 i

private def singletonRoute {V : Type u} (edge : V → V → Prop) (x : V) :
    Route edge [x] 0 x x :=
  ⟨singleton edge x,rfl,rfl,fun _ => by simp [singleton]⟩

theorem no_opposite_touches {N m lower upper : Nat} (two : 2 ≤ m)
    (sides : Bool → List (Fin N))
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (x : Fin N) (outside : x ∉ pool sides)
    (i : Bool) (a : Fin N) (ha : a ∈ sides i) (b : Fin N) (hb : b ∈ sides (!i))
    (xa : colour x a=blue) (xb : colour x b=blue) : False := by
  obtain ⟨route⟩ := paths i (!i) a ha b hb (apart i a ha b hb) (2*m-1) low high
    (by cases i <;> simp [parity] <;> omega)
  have fresh : ∀ j k,route.path.vertex j ≠ (singleton (fun u v => colour u v=blue) x).vertex k := by
    intro j k same
    change route.path.vertex j=x at same
    exact outside (same ▸ route.inside j)
  have exit : colour (route.path.vertex ⟨(2*m-1+1)-1,by omega⟩) x=blue := by
    have endpoint := route.ends
    simpa only [show 2*m-1+1-1=2*m-1 by omega,endpoint] using (symmetric b x).trans xb
  have enter : colour x (route.path.vertex ⟨0,by omega⟩)=blue := by
    rw [route.starts]
    exact xa
  have cycle := OddReturn.closePaths colour blue (by omega) (by decide) route.path
    (singleton _ x) fresh exit enter
  exact cycleFree (by simpa only [show (2*m-1+1)+1=2*m+1 by omega] using cycle)

theorem new_same_side_not_blue {N m lower upper : Nat} (two : 2 ≤ m)
    (sides added : Bool → List (Fin N))
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-2) (high : 2*m-2 ≤ upper)
    (outside : ∀ i,∀ x ∈ added i,x ∉ pool sides)
    (attachments : ∀ i,∀ x ∈ added i,TwoAttachments (fun u v => colour u v=blue) (sides (!i)) x)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (i : Bool) (x : Fin N) (hx : x ∈ added i) (y : Fin N) (hy : y ∈ added i)
    (different : x ≠ y) : colour x y ≠ blue := by
  intro xy
  obtain ⟨b,hb,_,_,_,xb,_⟩ := attachments i x hx
  obtain ⟨a,ha,ya,ab⟩ := choose_attachment_avoiding (attachments i y hy) b
  obtain ⟨route⟩ := paths (!i) (!i) a ha b hb ab (2*m-2) low high
    (by simp [parity]; omega)
  have xFresh : x ∉ [y] := by simpa using different
  let short := (singletonRoute (fun u v => colour u v=blue) y).prepend x xFresh xy
  have fresh : ∀ j k,route.path.vertex j ≠ short.path.vertex k := by
    intro j k equal
    have member := short.inside k
    have which : short.path.vertex k=x ∨ short.path.vertex k=y := by simpa using member
    rcases which with isX | isY
    · exact outside i x hx ((equal.trans isX) ▸ route.inside j)
    · exact outside i y hy ((equal.trans isY) ▸ route.inside j)
  have exit : colour (route.path.vertex ⟨(2*m-2+1)-1,by omega⟩)
      (short.path.vertex ⟨0,by decide⟩)=blue := by
    rw [short.starts]
    simpa only [show 2*m-2+1-1=2*m-2 by omega,route.ends] using (symmetric b x).trans xb
  have enter : colour (short.path.vertex ⟨1,by decide⟩)
      (route.path.vertex ⟨0,by omega⟩)=blue := by
    rw [short.ends,route.starts]
    exact ya
  have cycle := OddReturn.closePaths colour blue (by omega) (by decide) route.path short.path fresh exit enter
  exact cycleFree (by simpa only [show (2*m-2+1)+2=2*m+1 by omega] using cycle)

theorem enlarged_independent {N m lower upper : Nat} (two : 2 ≤ m)
    (sides added : Bool → List (Fin N))
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (independent : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y ≠ blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-2) (high : 2*m-1 ≤ upper)
    (outside : ∀ i,∀ x ∈ added i,x ∉ pool sides)
    (attachments : ∀ i,∀ x ∈ added i,TwoAttachments (fun u v => colour u v=blue) (sides (!i)) x)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ i,∀ x ∈ grown sides added i,∀ y ∈ grown sides added i,x ≠ y → colour x y ≠ blue := by
  intro i x hx y hy different edge
  rcases List.mem_append.mp hx with oldX | newX <;>
    rcases List.mem_append.mp hy with oldY | newY
  · exact independent i x oldX y oldY different edge
  · obtain ⟨b,hb,_,_,_,yb,_⟩ := attachments i y newY
    exact no_opposite_touches two sides apart colour symmetric blue paths (by omega) high cycleFree
      y (outside i y newY) i x oldX b hb ((symmetric y x).trans edge) yb
  · obtain ⟨b,hb,_,_,_,xb,_⟩ := attachments i x newX
    exact no_opposite_touches two sides apart colour symmetric blue paths (by omega) high cycleFree
      x (outside i x newX) i y oldY b hb edge xb
  · exact new_same_side_not_blue two sides added colour symmetric blue paths low (by omega)
      outside attachments cycleFree i x newX y newY different edge

theorem enlarged_apart {N m lower upper : Nat} (two : 2 ≤ m)
    (sides added : Bool → List (Fin N))
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-1) (high : 2*m-1 ≤ upper)
    (outside : ∀ i,∀ x ∈ added i,x ∉ pool sides)
    (attachments : ∀ i,∀ x ∈ added i,TwoAttachments (fun u v => colour u v=blue) (sides (!i)) x)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ i,∀ x ∈ grown sides added i,∀ y ∈ grown sides added (!i),x ≠ y := by
  have inPool : ∀ i,∀ x ∈ sides i,x ∈ pool sides := by
    intro i x hx
    cases i
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  intro i x hx y hy same
  subst y
  rcases List.mem_append.mp hx with oldX | newX <;>
    rcases List.mem_append.mp hy with oldY | newY
  · exact apart i x oldX x oldY rfl
  · exact outside (!i) x newY (inPool i x oldX)
  · exact outside i x newX (inPool (!i) x oldY)
  · obtain ⟨a,ha,_,_,_,xa,_⟩ := attachments (!i) x newY
    obtain ⟨b,hb,_,_,_,xb,_⟩ := attachments i x newX
    have aSide : a ∈ sides i := by simpa using ha
    exact no_opposite_touches two sides apart colour symmetric blue paths low high cycleFree
      x (outside i x newX) i a aSide b hb xa xb

#check no_opposite_touches
#print axioms no_opposite_touches
#check new_same_side_not_blue
#print axioms new_same_side_not_blue
#check enlarged_independent
#print axioms enlarged_independent
#check enlarged_apart
#print axioms enlarged_apart

end Erdos556External.BipartiteLayerCleaning
