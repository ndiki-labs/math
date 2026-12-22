module
import all C20LongStart
import all TeamC20Long7HighTable
import all TeamC20Long7Table
import all TeamC20Long8Table

namespace Erdos556External.TeamC20LongDetours
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 14≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (mode : (p=16 ∧ q=7 ∧ Fintype.card V+13≤4*δ) ∨
      (p=17 ∧ ((q=7 ∧ Fintype.card V+6≤4*δ) ∨ (q=8 ∧ Fintype.card V+13≤4*δ)))) :
    Extends P ∨ OutsideExtension P Q := by
  rcases mode with ⟨rfl,rfl,density⟩|⟨rfl,⟨rfl,density⟩|⟨rfl,density⟩⟩
  · exact C20LongStart.extend (minimumP:=16) (surplus:=13) (present:=10141282173668590862233499860994)
      (possible:=10141436919715339448345687752958) G minimum stock density P Q apart
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) TeamC20Long7High.coverage
  · exact C20LongStart.extend (minimumP:=17) (surplus:=6) (present:=10141282173668590862233499860994)
      (possible:=10141436919715339448345687752958) G minimum stock density P Q apart
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) TeamC20Long7.coverage
  · exact C20LongStart.extend (minimumP:=17) (surplus:=13) (present:=1329238137067089541494669293780205570)
      (possible:=1329258419940928972173565985155711486) G minimum stock density P Q apart
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) TeamC20Long8.coverage

#print axioms extend
end Erdos556External.TeamC20LongDetours
