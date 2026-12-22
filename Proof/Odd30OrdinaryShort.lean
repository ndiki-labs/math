module
public meta import Lean.PrivateName
import all Odd30OrdinaryLong
import all TeamC63Ordinary
import all Odd31ThreeDetour10
import all Odd31SixDetour10
import all Odd36CloseDetour14
import all OddFourDetour14
import all Odd36FiveDetour
import all Odd36SixDetour
import all OddPathNine12
import all OddPathTen14
import all OddPathEleven14

namespace Erdos556External.Odd30OrdinaryShort
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
open Odd30OrdinaryLongNumbers
set_option autoImplicit false

macro "odd30SmallPath%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

private theorem short10 : Odd31CloseDetour10.ShortDetours :=
  TeamC63Ordinary.short_detours Odd31ThreeDetour10.extend Odd31SixDetour10.extend

private theorem short14 : Odd36CloseDetour14.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong kind P Q apart
  rcases kind with rfl|rfl|rfl
  · exact OddFourDetour14.extend G minimum margin pLong P Q apart
  · exact Odd36FiveDetour.extend G minimum margin stock pLong P Q apart
  exact Odd36SixDetour.extend G minimum margin stock pLong P Q apart

private theorem dense_short {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 36≤δ) (density : Fintype.card V+14≤4*δ) (ambient : 120≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤16) : Extends P := by
  by_cases short : p≤6
  · exact odd30SmallPath% G minimum (by omega) (by omega) P lower
  rcases (show p=7 ∨ p=8 ∨ p=9 ∨ p=10 ∨ p=11 ∨ 12≤p by omega) with rfl|rfl|rfl|rfl|rfl|long
  · exact OddPathSeven11.extend G minimum (by omega) (by omega) P
  · exact OddPathEight11.extend G minimum (by omega) (by omega) P
  · exact OddPathNine12.extend G minimum (by omega) (by omega) P
  · exact OddPathTen14.extend G minimum (by omega) density P
  · exact OddPathEleven14.extend G minimum (by omega) density P
  classical
  by_contra absent
  have estimate : p+6≤4*(δ-(p+2-1)) := by omega
  rcases EvenExteriorBlock.recruit (threshold:=p+2) G minimum (by omega) P estimate absent with
    ⟨⟨block⟩⟩ | small
  · have ready : Enough p 8 (p+2-1) := by
      rw [Enough,ite_eq_left (by decide : 8<14)]
      unfold shortCapacity
      omega
    obtain ⟨i,j,far,near,q,qlong,Q,apart,enter,leave⟩ :=
      EvenAdaptiveExteriorRoutes.route_from_block G
        (fun D few=>connected D (by omega)) P block (by omega) (by omega) (by omega) ready
    exact absent (Odd36CloseDetour14.close_detour (span:=8) G short14 minimum density
      (by omega) long qlong P Q apart (fun r lo hi _ _=>by omega) i j far (by omega) enter leave)
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (stockEnough : stock mode-1≤δ) (density : Fintype.card V+(margin mode-3)≤4*δ)
    (ambient : 120≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤16) : Extends P := by
  cases mode <;> simp only [stock,margin] at stockEnough density
  all_goals first
    | exact dense_short G (by omega) (by omega) ambient minimum connected P lower upper
    | exact Odd31ShortOrdinaryAdvance11.extend G (by omega) (by omega) ambient
        minimum connected P lower upper
    | exact Odd31ShortOrdinaryAdvance10.extend G short10 (by omega) (by omega) ambient
        minimum connected P lower upper

theorem close : Odd30OrdinaryLong.Closer := by
  intro V _ p q δ span G mode stockEnough density minimum lower roof qLow P Q apart
    longer i j far near enter leave
  cases mode <;> simp only [stock,margin] at stockEnough density
  all_goals first
    | exact Odd36CloseDetour14.close_detour G short14 minimum (by omega) (by omega) (by omega) qLow
        P Q apart longer i j far near enter leave
    | exact Odd31CloseDetour11.close_detour G Odd31ShortOrdinaryAdvance11.short_detours minimum
        (by omega) (by omega) (by omega) (by omega) qLow P Q apart longer i j far near enter leave
    | exact Odd31CloseDetour10.close_detour G short10 minimum
        (by omega) (by omega) (by omega) (by omega) qLow P Q apart longer i j far near enter leave

#print axioms extend
#print axioms close
end Erdos556External.Odd30OrdinaryShort
