module
public meta import Lean.PrivateName
import all Odd29OrdinaryLong
import all Odd29ShortOrdinary9
import all Odd29ShortOrdinary10
import all Odd29PathFive9
import all Odd29PathSix9
import all Odd29ThreeDetour9
import all Odd29FourDetour9
import all Odd29FourDetour10
import all Odd29FiveDetour9
import all Odd29SixDetour9
import all Odd29PathSeven9Stock45
import all Odd29PathEight9Stock45
import all Odd29PathNine9Stock45
import all Erdos556External.OddAdaptivePathAdvance
import all Odd36CloseDetour14
import all OddFourDetour14
import all Odd36FiveDetour
import all Odd36SixDetour
import all OddPathSeven11
import all OddPathEight11
import all OddPathNine12
import all OddPathTen14
import all OddPathEleven14

namespace Erdos556External.Odd29ShortOrdinaryMixed

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
open Odd29OrdinaryLongNumbers
set_option autoImplicit false

macro "odd29MixedSmallPath%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

private theorem short14 : Odd36CloseDetour14.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong kind P Q apart
  rcases kind with rfl|rfl|rfl
  · exact OddFourDetour14.extend G minimum margin pLong P Q apart
  · exact Odd36FiveDetour.extend G minimum margin stock pLong P Q apart
  exact Odd36SixDetour.extend G minimum margin stock pLong P Q apart

private theorem dense_short {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 35≤δ) (density : Fintype.card V+14≤4*δ) (ambient : 116≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤16) : Extends P := by
  by_cases short : p≤6
  · exact odd29MixedSmallPath% G minimum (by omega) (by omega) P lower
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

private theorem advance_very_short {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 45≤δ) (density : Fintype.card V+9≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤9) : Extends P := by
  by_cases small : p≤4
  · exact odd29MixedSmallPath% G minimum (by omega) (by omega) P lower
  rcases (show p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact Odd29PathFive9.extend G minimum (by omega) density P
  · exact Odd29PathSix9.extend G minimum (by omega) density P
  · exact Odd29PathSeven9Stock45.extend G minimum stock density P
  · exact Odd29PathEight9Stock45.extend G minimum stock density P
  exact Odd29PathNine9Stock45.extend G minimum stock density P

theorem short9 : Odd29CloseDetour9.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong roof kind P Q apart
  rcases kind with rfl|rfl|rfl|rfl
  · exact Odd29ThreeDetour9.extend G minimum margin (by omega) pLong roof P Q apart
  · exact Odd29FourDetour9.extend G minimum margin stock pLong roof P Q apart
  · exact Odd29FiveDetour9.extend G minimum margin (by omega) pLong roof P Q apart
  exact Odd29SixDetour9.extend G minimum margin (by omega) pLong roof P Q apart

theorem short10 : Odd29CloseDetour10.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong roof kind P Q apart
  rcases kind with rfl|rfl|rfl|rfl
  · exact Odd29ThreeDetour9.extend G minimum (by omega) stock pLong roof P Q apart
  · exact Odd29FourDetour10.extend G minimum margin stock pLong roof P Q apart
  · exact Odd29FiveDetour9.extend G minimum (by omega) stock pLong roof P Q apart
  exact Odd29SixDetour9.extend G minimum (by omega) stock pLong roof P Q apart

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (stockEnough : stock mode-1≤δ) (density : Fintype.card V+(margin mode-3)≤4*δ)
    (ambient : 116≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤16) : Extends P := by
  cases mode <;> simp only [stock,margin] at stockEnough density
  all_goals first
    | exact dense_short G (by omega) (by omega) ambient minimum connected P lower upper
    | have floor : 45≤δ := by omega
      have margin9 : Fintype.card V+9≤4*δ := by omega
      by_cases small : p≤9
      · exact advance_very_short G floor margin9 minimum P lower small
      first
        | exact Odd29ShortOrdinary10.extend (m:=29) G short10 (by decide)
            floor (by omega) (by omega) minimum connected P (by omega) upper
        | exact Odd29ShortOrdinary9.extend (m:=29) G short9 (by decide)
            (by omega) margin9 (by omega) minimum connected P (by omega) upper

theorem close : Odd29OrdinaryLong.Closer := by
  intro V _ p q δ span G mode stockEnough density minimum lower roof qLow P Q apart
    longer i j far near enter leave
  cases mode <;> simp only [stock,margin] at stockEnough density
  all_goals first
    | exact Odd36CloseDetour14.close_detour G short14 minimum (by omega) (by omega) (by omega) qLow
        P Q apart longer i j far near enter leave
    | exact Odd29CloseDetour10.close_detour G short10 minimum (by omega) (by omega) (by omega) roof qLow
        P Q apart longer i j far near enter leave
    | exact Odd29CloseDetour9.close_detour G short9 minimum (by omega) (by omega) (by omega) roof qLow
        P Q apart longer i j far near enter leave

#print axioms extend
#print axioms close
end Erdos556External.Odd29ShortOrdinaryMixed
