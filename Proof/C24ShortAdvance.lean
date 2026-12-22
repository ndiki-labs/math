module
import all C24ShortRows
import all C24StockSeventeen
import all ShortGrowthEight
import all C32ShortConnectivity
import all RichShortNoLoop

namespace Erdos556External.C24ShortAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C24ProfileTables C24ShortBook ShortExteriorSplice
set_option autoImplicit false
set_option maxRecDepth 32768
universe u

theorem advance {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V) (s : Fin 94)
    (later : 48≤s.val) (size : Fintype.card V=s.val-1)
    (minimum : ∀ x,degree s.val-1≤TwoPathExtension.degree G.Adj x)
    (network : ∀ D : Set V,D.ncard<links s.val-1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤15) : ExtendsBy P (23-p) := by
  classical
  let d := C24ProfileTables.degree s.val
  let m := 4*d-s.val-3
  have bounds : ∀ j : Fin 94,48≤j.val → j.val+4≤4*C24ProfileTables.degree j.val := by decide +kernel
  have margin := bounds s later
  change s.val+4≤4*d at margin
  have positive : 1≤m := by dsimp [m];omega
  have dense : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have gain8 (next : ExtendsBy P 8) : ExtendsBy P (23-p) := by
    obtain ⟨gap,gain,small,R,first,last⟩ := next
    exact ⟨gap,gain,by omega,R,first,last⟩
  have oldGain (next : C36PathGrowth.ExtendsShort P) : ExtendsBy P (23-p) := by
    obtain ⟨gap,gain,small,R,first,last⟩ := next
    exact ⟨gap,gain,by omega,R,first,last⟩
  have count : Nat.card (Outside P)=s.val-1-(p+1) := by
    have order := card_outside P
    rw [Nat.card_eq_fintype_card]
    omega
  obtain ⟨mode,fan,payment⟩ := ready s later p long short
  unfold allowed at payment
  split at payment
  · exact oldGain (C36PathGrowth.of_extends
      (RichShortNoLoop.extend G minimum P long payment.2 (by omega)))
  · exact oldGain (C32ShortConnectivity.extend_of_cut G minimum payment.2.1 positive dense
      payment.2.2 network P long payment.1)
  · obtain ⟨fpos,stock,cut,componentRoom,fanRoom,bridgeRoom⟩ := payment
    exact gain8 (ShortGrowthEight.extend G P long minimum fpos stock dense network cut
      (count.symm ▸ componentRoom) (count.symm ▸ fanRoom) bridgeRoom)
  · obtain ⟨range,stock,cut,volume,bridgeRoom⟩ := payment
    exact C24WindowStock.at_stock G P range stock minimum dense network cut bridgeRoom
      (count.symm ▸ volume)
  · obtain ⟨eqP,eqDegree,cut,volume⟩ := payment
    subst p
    have minimum17 (v : V) : 17≤TwoPathExtension.degree G.Adj v := by
      have h := minimum v
      omega
    have dense17 : Fintype.card V+m≤68 := by omega
    exact gain8 (C24StockSeventeen.extend G P minimum17 dense17 positive network cut
      (count.symm ▸ volume))
  exact False.elim payment

#print axioms advance
end Erdos556External.C24ShortAdvance
