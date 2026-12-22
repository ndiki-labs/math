module
import all Odd31CycleMixed
import all Odd31ShortOrdinaryAdvance10
import all Odd31ShortOrdinaryAdvance11
import all Odd31FourDetour10
import all Odd31FiveDetour10

namespace Erdos556External.TeamC63Ordinary
open SimpleGraph Erdos556 Erdos556.OddWindows PathExtension TwoPathExtension
open Odd31OrdinaryLongNumbers
set_option autoImplicit false

def ShortCase (q : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] {δ p : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+10≤4*δ → 47≤δ → 10≤p → p≤60 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ i j,P.vertex i≠Q.vertex j) → Extends P ∨ OutsideExtension P Q

theorem short_detours (three : ShortCase 3) (six : ShortCase 6) :
    Odd31CloseDetour10.ShortDetours := by
  intro V _ δ p q G minimum density stock low high kind P Q apart
  rcases kind with rfl|rfl|rfl|rfl
  · exact three G minimum density stock low high P Q apart
  · exact Odd31FourDetour10.extend G minimum density stock low high P Q apart
  · exact Odd31FiveDetour10.extend G minimum density stock low high P Q apart
  exact six G minimum density stock low high P Q apart

theorem short (three : ShortCase 3) (six : ShortCase 6) : Odd31CycleMixed.Short := by
  intro V _ p δ G mode stockEnough density ambient minimum connected P low high
  cases mode <;> simp only [stock,margin] at stockEnough density
  all_goals first
    | exact Odd31ShortOrdinaryAdvance11.extend G (by omega) (by omega) (by omega)
        minimum connected P low high
    | exact Odd31ShortOrdinaryAdvance10.extend G (short_detours three six) (by omega) (by omega)
        (by omega) minimum connected P low high

theorem close (three : ShortCase 3) (six : ShortCase 6) : Odd31OrdinaryLong.Closer := by
  intro V _ p q δ span G mode stockEnough density minimum low high qLow P Q apart
    longer i j far near enter leave
  cases mode <;> simp only [stock,margin] at stockEnough density
  all_goals first
    | exact Odd31CloseDetour11.close_detour G Odd31ShortOrdinaryAdvance11.short_detours
        minimum (by omega) (by omega) (by omega) high qLow P Q apart longer i j far near enter leave
    | exact Odd31CloseDetour10.close_detour G (short_detours three six)
        minimum (by omega) (by omega) (by omega) high qLow P Q apart longer i j far near enter leave

#print axioms short_detours
#print axioms short
#print axioms close
end Erdos556External.TeamC63Ordinary
