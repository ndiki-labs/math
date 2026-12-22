module
public meta import Lean.PrivateName
import all C28ShortRows
import all C28SecondStockSaving
import all C28TwoMoreShort
import all C32ShortConnectivity
import all Erdos556External.TriangleEvenCycle116

namespace Erdos556External.C28ShortAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C28ProfileTables C28ShortBook
set_option autoImplicit false
set_option maxRecDepth 32768
universe u

macro "c28RichShort%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.TriangleEvenCycle116 `Erdos556External.TriangleEvenCycle116.short_extension))

theorem advance {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V) (s : Fin 110)
    (later : 56≤s.val) (size : Fintype.card V=s.val-1)
    (minimum : ∀ x,degree s.val-1≤TwoPathExtension.degree G.Adj x)
    (network : ∀ D : Set V,D.ncard<links s.val-1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤15) : C36PathGrowth.ExtendsShort P := by
  let d := C28ProfileTables.degree s.val
  let m := 4*d-s.val-3
  have bounds : ∀ j : Fin 110,56≤j.val → j.val+4≤4*C28ProfileTables.degree j.val := by decide +kernel
  have margin := bounds s later
  change s.val+4≤4*d at margin
  have positive : 1≤m := by dsimp [m];omega
  have dense : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  obtain ⟨mode,fan,payment⟩ := ready s later p long short
  unfold allowed at payment
  split at payment
  · exact C36PathGrowth.of_extends ((c28RichShort%) G minimum P long (by omega) (by omega))
  · exact C32ShortConnectivity.extend_of_cut G minimum payment.2.1 positive dense payment.2.2 network P long payment.1
  · obtain ⟨fpos,stock,count,boundary,cut,room⟩ := payment
    exact C28TwoMoreShort.extend_of_cut G minimum fpos stock (size ▸ count)
      (by simpa only [size] using boundary) room dense cut network P long
  · obtain ⟨fpos,stock,count,room⟩ := payment
    exact C28SecondStockSaving.extend_of_budget G minimum fpos stock (size ▸ count) dense room network P long
  · obtain ⟨fpos,stock,count,room⟩ := payment
    exact C28SecondStockSaving.extend_of_margin G minimum fpos stock (size ▸ count) dense room P long
  exact False.elim payment

#print axioms advance
end Erdos556External.C28ShortAdvance
