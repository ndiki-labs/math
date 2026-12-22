module
public meta import Lean.PrivateName
import all C26ShortRows
import all ShortGrowthEight
import all C28TwoMoreShort
import all C32ShortConnectivity
import all Erdos556External.TriangleEvenCycle116

namespace Erdos556External.C26ShortAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C26ProfileTables C26ShortBook
set_option autoImplicit false
set_option maxRecDepth 32768
universe u

macro "c26RichShort%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.TriangleEvenCycle116 `Erdos556External.TriangleEvenCycle116.short_extension))

theorem advance {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V) (s : Fin 102)
    (later : 52≤s.val) (size : Fintype.card V=s.val-1)
    (minimum : ∀ x,degree s.val-1≤TwoPathExtension.degree G.Adj x)
    (network : ∀ D : Set V,D.ncard<links s.val-1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤15) : ShortExteriorSplice.ExtendsBy P 8 := by
  classical
  let d := C26ProfileTables.degree s.val
  let m := 4*d-s.val-3
  have bounds : ∀ j : Fin 102,52≤j.val → j.val+4≤4*C26ProfileTables.degree j.val := by decide +kernel
  have margin := bounds s later
  change s.val+4≤4*d at margin
  have positive : 1≤m := by dsimp [m];omega
  have dense : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have widen (next : C36PathGrowth.ExtendsShort P) : ShortExteriorSplice.ExtendsBy P 8 := by
    obtain ⟨gap,gain,small,R,first,last⟩ := next
    exact ⟨gap,gain,by omega,R,first,last⟩
  obtain ⟨mode,fan,payment⟩ := ready s later p long short
  unfold allowed at payment
  split at payment
  · exact widen (C36PathGrowth.of_extends ((c26RichShort%) G minimum P long (by omega) (by omega)))
  · exact widen (C32ShortConnectivity.extend_of_cut G minimum payment.2.1 positive dense payment.2.2 network P long payment.1)
  · obtain ⟨fpos,stock,count,boundary,cut,room⟩ := payment
    exact widen (C28TwoMoreShort.extend_of_cut G minimum fpos stock (size ▸ count)
      (by simpa only [size] using boundary) room dense cut network P long)
  · obtain ⟨fpos,stock,cut,componentRoom,fanRoom,bridgeRoom⟩ := payment
    have count : Nat.card (Outside P)=s.val-1-(p+1) := by
      have order := card_outside P
      rw [Nat.card_eq_fintype_card]
      omega
    exact ShortGrowthEight.extend G P long minimum fpos stock dense network cut
      (count.symm ▸ componentRoom) (count.symm ▸ fanRoom) bridgeRoom
  exact False.elim payment

#print axioms advance
end Erdos556External.C26ShortAdvance
