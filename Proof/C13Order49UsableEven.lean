module
public meta import Lean.PrivateName
import all C13Order48ReservedRoutes

/-! Same-shore returns between vertices with distinct usable neighbours.
The two reserved endpoints are removed from the opposite shore when
counting common-neighbour availability. -/
namespace Erdos556External.C13Order49UsableEven

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
set_option autoImplicit false

macro "c13reserved49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48ReservedRoutes name.getId))

macro "c13shore49%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

private abbrev masked {m : Nat} (H : Graph m) (S : Finset (Fin m)) : Graph m := (c13reserved49% Erdos556External.C13Order48ReservedRoutes.masked) H S

theorem return_path {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (A : Finset (Fin m)) (stock : 5≤A.card) (onA : A⊆side part (!c))
    (degreeA : ∀ z∈A,13≤H.degreeIn (sideList part c) z)
    (shore : (side part c).card≤20)
    {x y u v : Fin m} (hx : x∈side part c) (hy : y∈side part c)
    (hu : u∈side part (!c)) (hv : v∈side part (!c))
    (ne : x≠y) (uv : u≠v) (xu : H.Adj x u) (vy : H.Adj v y)
    (usableU : (side part c).card≤H.degreeIn (sideList part c) u+9)
    (usableV : (side part c).card≤H.degreeIn (sideList part c) v+9)
    (j : Nat) (lo : 1≤j) (hi : j≤3) :
    Nonempty (H.SimplePath (2*(j+1)+2) x y) := by
  classical
  let S : Finset (Fin m) := {x,y}
  let K := masked H S
  let q : Fin m→Bool := fun z=>if z∈S then !c else part z
  let P := (A.erase u).erase v
  have opposite (z : Fin m) (hz : z∈side part (!c)) : z∉S := by
    intro zs
    have val := (member part (!c) z).mp hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at zs
    rcases zs with rfl|rfl
    · have eq := ((member part c _).mp hx).symm.trans val
      cases c <;> cases eq
    · have eq := ((member part c _).mp hy).symm.trans val
      cases c <;> cases eq
  have sameOn (z : Fin m) (hz : z∈side part (!c)) : z∈side q (!c) := by
    exact (member q (!c) z).mpr (by simpa [q,opposite z hz] using (member part (!c) z).mp hz)
  have other : side q c=side part c\S := by
    ext z
    rw [member,Finset.mem_sdiff,member]
    by_cases atS : z∈S
    · cases c <;> simp [q,atS]
    simp [q,atS]
  have inside : S⊆side part c := by
    intro z hz
    rw [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    exact hx
    exact hy
  have two : S.card=2 := by simp [S,ne]
  have otherSize : (side q c).card+2=(side part c).card := by
    rw [other,Finset.card_sdiff_of_subset inside,←two]
    exact Nat.sub_add_cancel (Finset.card_le_card inside)
  have degree (z : Fin m) (hz : z∈side part (!c)) :
      H.degreeIn (sideList part c) z≤ K.degreeIn (sideList q c) z+2 := by
    have same : neighbors K q (!c) z=neighbors H part (!c) z\S := by
      ext w
      rw [neighbors_spec,Finset.mem_sdiff,neighbors_spec]
      simp only [Bool.not_not,other,Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨ws,wout⟩,adj⟩
        exact ⟨⟨ws,adj.1⟩,wout⟩
      rintro ⟨⟨ws,adj⟩,wout⟩
      exact ⟨⟨ws,wout⟩,adj,opposite z hz,wout⟩
    have debt := Finset.card_sdiff_add_card_inter (neighbors H part (!c) z) S
    have lost := Finset.card_le_card (Finset.inter_subset_right (s₁:=neighbors H part (!c) z) (s₂:=S))
    have old := neighbors_card H part (!c) z
    have new := neighbors_card K q (!c) z
    rw [same,Bool.not_not] at new
    rw [Bool.not_not] at old
    omega
  have fromA (z : Fin m) (hz : z∈P) : z∈A ∧ z≠u ∧ z≠v := by
    obtain ⟨zv,rest⟩ := Finset.mem_erase.mp hz
    obtain ⟨zu,a⟩ := Finset.mem_erase.mp rest
    exact ⟨a,zu,zv⟩
  have pool : j≤P.card := by
    have e (R : Finset (Fin m)) (z : Fin m) := (c13shore49% Erdos556External.C13TerminalShoreRoutes.erase_cost) R z
    have a := e A u
    have b := e (A.erase u) v
    change _≤P.card+1 at b
    omega
  have helper (z : Fin m) (hz : z∈P) : 11≤K.degreeIn (sideList q c) z := by
    have a := degreeA z (fromA z hz).1
    have b := degree z (onA (fromA z hz).1)
    omega
  have du := degree u hu
  have dv := degree v hv
  obtain ⟨out⟩ : Nonempty (K.SimplePath (2*(j+1)) u v) := by
    apply C13TerminalEvenRoutes.from_shore_pool K q (!c) j lo u v
      (sameOn u hu) (sameOn v hv) uv P pool
      (fun z hz=>sameOn z (onA (fromA z hz).1)) (fun z hz=>(fromA z hz).2)
    · intro z hz
      rw [Bool.not_not]
      have h := helper z hz
      omega
    · intro z hz
      rw [Bool.not_not]
      have h := helper z hz
      omega
    intro a ha b hb
    rw [Bool.not_not]
    have h := helper a ha
    have h' := helper b hb
    omega
  exact (c13reserved49% Erdos556External.C13Order48ReservedRoutes.attach) H ne xu vy out (by omega)

#print axioms return_path
end Erdos556External.C13Order49UsableEven
