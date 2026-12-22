module
import all C13GirthNineSpanningCandidate

/-! Christian Hissibini, private. Prescribed odd paths from a nearly complete shore to a vertex with at least two neighbours on that shore. -/
namespace Erdos556External.C13NearCompleteShore

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false

private theorem erase_cost {V : Type} [DecidableEq V] (S : Finset V) (x : V) :
    S.card≤(S.erase x).card+1 := by
  by_cases has : x∈S
  · rw [Finset.card_erase_of_mem has]
    omega
  rw [Finset.erase_eq_of_notMem has]
  omega

theorem routes {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (leftSize : 17≤(side part c).card) (rightSize : 17≤(side part (!c)).card)
    (denseRows : ∀ u∈side part c,(side part (!c)).card≤G.degreeIn (sideList part (!c)) u+2)
    (x y : Fin n) (xSide : x∈side part c) (ySide : y∈side part (!c))
    (degY : 2≤G.degreeIn (sideList part c) y) :
    ∀ l : Nat,7≤l → l≤11 → l%2=1 → Nonempty (G.SimplePath l x y) := by
  classical
  let eligible := (neighbors G part (!c) y).erase x
  have eligibleCount : 1≤eligible.card := by
    have after := erase_cost (neighbors G part (!c) y) x
    rw [neighbors_card,Bool.not_not] at after
    change _≤eligible.card+1 at after
    omega
  obtain ⟨last,inEligible⟩ := Finset.card_pos.mp (by omega : 0<eligible.card)
  obtain ⟨lastApart,hits⟩ := Finset.mem_erase.mp inEligible
  obtain ⟨sideLast,edgeLast⟩ := neighbors_spec.mp hits
  have inLeft : last∈side part c := by simpa only [Bool.not_not] using sideLast
  let reserve := ((side part c).erase x).erase last
  have ample : 15≤reserve.card := by
    have a := erase_cost (side part c) x
    have b := erase_cost ((side part c).erase x) last
    change _≤reserve.card+1 at b
    omega
  have mem (u : Fin n) (hu : u∈reserve) : u∈side part c :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
  have clean (u : Fin n) (hu : u∈reserve) : u≠x ∧ u≠last :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,(Finset.mem_erase.mp hu).1⟩
  intro l lower upper parity
  let j := (l-3)/2
  have length : 2*(j+1)+1=l := by dsimp [j];omega
  have jCap : j≤4 := by dsimp [j];omega
  have dx := denseRows x xSide
  have dl := denseRows last inLeft
  rw [←length]
  apply C13FreshCommonNeighbours.from_shore_pool G part c j x last y xSide inLeft ySide
    lastApart.symm (G.symmetric edgeLast) reserve (by omega) mem clean
  · omega
  · intro u hu
    have du := denseRows u (mem u hu)
    omega
  · intro u hu
    have du := denseRows u (mem u hu)
    omega
  intro u hu v hv
  have du := denseRows u (mem u hu)
  have dv := denseRows v (mem v hv)
  omega

set_option pp.fullNames true in
#check @routes
#print axioms routes

end Erdos556External.C13NearCompleteShore
