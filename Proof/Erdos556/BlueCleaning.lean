module
import all Erdos556.DenseCorePaths
import all Erdos556.OddReturn

/-! Christian Hissibini, private #556 formalization.
Source r85 / audit r78: after layers, two touched blue anchors would close
the target through two/three actual edges in J. This proves at most ONE
touched anchor, retaining the separate long-path transport hypotheses.
-/
namespace Erdos556.BlueCleaning

open OddWindows (Path)

structure AnchoredPath {N s : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (label : Fin s → Fin N) (q : Nat) (a b : Fin N) where
  positive : 0 < q
  path : Path (fun x y => colour x y = c) q
  first : path.vertex ⟨0, positive⟩ = a
  last : path.vertex ⟨q-1, by omega⟩ = b
  fresh : ∀ i j, path.vertex i ≠ label j

def liftCorePath {N s r : Nat} {colour : EdgeColouring N} {c : Fin 3}
    {edge : Fin s → Fin s → Prop} (label : Fin s → Fin N)
    (injective : Function.Injective label)
    (coloured : ∀ u v, edge u v → colour (label u) (label v) = c)
    (path : Path edge r) : Path (fun x y => colour x y = c) r where
  vertex := label ∘ path.vertex
  injective := injective.comp path.injective
  step := fun i => coloured _ _ (path.step i)

theorem closeAlongCore {N s q r : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (symmetric : ∀ x y, colour x y = colour y x)
    (label : Fin s → Fin N) (injective : Function.Injective label)
    (edge : Fin s → Fin s → Prop)
    (coloured : ∀ u v, edge u v → colour (label u) (label v) = c)
    (a b : Fin N) (u v : Fin s) (inside : AnchoredPath colour c label q a b)
    (positiveR : 0 < r) (corePath : Path edge r)
    (first : corePath.vertex ⟨0, positiveR⟩ = v)
    (last : corePath.vertex ⟨r-1, by omega⟩ = u)
    (touchA : colour (label u) a = c) (touchB : colour (label v) b = c) :
    MonochromaticCycle (q+r) colour := by
  have positiveQ := inside.positive
  let back := liftCorePath label injective coloured corePath
  have disjoint : ∀ i j, inside.path.vertex i ≠ back.vertex j := by
    intro i j
    exact inside.fresh i (corePath.vertex j)
  have exit : colour (inside.path.vertex ⟨q-1, by omega⟩)
      (back.vertex ⟨0, positiveR⟩) = c := by
    change colour (inside.path.vertex _) (label (corePath.vertex _)) = c
    rw [inside.last, first, symmetric b (label v)]
    exact touchB
  have enter : colour (back.vertex ⟨r-1, by omega⟩)
      (inside.path.vertex ⟨0, inside.positive⟩) = c := by
    change colour (label (corePath.vertex _)) (inside.path.vertex _) = c
    rw [last, inside.first]
    exact touchA
  exact OddReturn.closePaths colour c inside.positive positiveR inside.path back
    disjoint exit enter

/-- A core with 2δ>s+2, simple blue attachments and the retained paths from
the layer argument touches at most one blue anchor. The short core paths and
the cycle contradiction are constructed; the retained long paths remain
explicit, in their actual graph and outside J.
-/
theorem atMostOneTouchedAnchor {N s d m : Nat} (colour : EdgeColouring N)
    (blue : Fin 3) (symmetricColour : ∀ x y, colour x y = colour y x)
    (label : Fin s → Fin N) (injective : Function.Injective label)
    (edge : Fin s → Fin s → Prop)
    (symmetric : ∀ {u v}, edge u v → edge v u) (loopless : ∀ x, ¬ edge x x)
    (coloured : ∀ u v, edge u v → colour (label u) (label v) = blue)
    (minimum : ∀ u, d ≤ (DenseCorePaths.neighbours edge u).length)
    (dense : s+2 < 2*d) (index : 2 ≤ m)
    (anchor : Fin N → Prop) (side : Fin N → Bool)
    (simpleAttachments : ∀ w a b, anchor a → anchor b →
      colour (label w) a = blue → colour (label w) b = blue → a=b)
    (sameSidePaths : ∀ a b, anchor a → anchor b → a ≠ b → side a = side b →
      Nonempty (AnchoredPath colour blue label (2*m-3) a b))
    (crossSidePaths : ∀ a b, anchor a → anchor b → a ≠ b → side a ≠ side b →
      Nonempty (AnchoredPath colour blue label (2*m-2) a b))
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ a b, anchor a → anchor b →
      (∃ u, colour (label u) a = blue) →
      (∃ v, colour (label v) b = blue) → a=b := by
  intro a b ha hb touchedA touchedB
  by_cases equal : a=b
  · exact equal
  obtain ⟨u, hu⟩ := touchedA
  obtain ⟨v, hv⟩ := touchedB
  have different : v ≠ u := by
    intro same
    subst v
    exact equal (simpleAttachments u a b ha hb hu hv)
  obtain ⟨⟨short, shortFirst, shortLast⟩, ⟨long, longFirst, longLast⟩⟩ :=
    DenseCorePaths.twoAndThreeEdgePaths edge symmetric loopless minimum dense v u different
  apply False.elim
  apply cycleFree
  by_cases same : side a = side b
  · obtain ⟨inside⟩ := sameSidePaths a b ha hb equal same
    have cycle := closeAlongCore colour blue symmetricColour label injective edge coloured
      a b u v inside (by decide) long longFirst longLast hu hv
    have size : (2*m-3)+4 = 2*m+1 := by omega
    simpa only [size] using cycle
  · obtain ⟨inside⟩ := crossSidePaths a b ha hb equal same
    have cycle := closeAlongCore colour blue symmetricColour label injective edge coloured
      a b u v inside (by decide) short shortFirst shortLast hu hv
    have size : (2*m-2)+3 = 2*m+1 := by omega
    simpa only [size] using cycle

end Erdos556.BlueCleaning
