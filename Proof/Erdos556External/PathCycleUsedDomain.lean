module
import all Erdos556External.PathCycleLongCycle

/-! Private #556, Christian Hissibini. The path counts VERTICES.
This proves only the used-domain upper bound stated below. It does not
assert the full FLPS formula or the #556 master theorem. -/
namespace Erdos556External.PathCycleUsedDomain
open RamseyC9 ExteriorBlockReduction PathCyclePrimitives
set_option autoImplicit false

theorem path_of_long_monochromatic_cycle {N m u : Nat} (three : 3≤m)
    (lower : m+2≤u) (upper : u≤2*m+1) (many : 2*u-1≤N)
    (G H : Graph N) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1))
    (long : G.HasCycleAtLeast (2*m+1) ∨ H.HasCycleAtLeast (2*m+1)) : HasPath G u := by
  rcases long with ⟨k,hk,vertices,injective,rim⟩ | ⟨k,hk,vertices,injective,rim⟩
  · exact path_from_cycle (by omega) (by omega) G ⟨vertices,injective,rim⟩
  · have actual : ContainsExact H k := ⟨vertices,injective,rim⟩
    rcases ConsecutiveCycleDescent.pair_from_long_cycle three G H covers hk (Or.inr actual) with
      (cycle | cycle) | cycle | cycle
    · exact path_from_cycle (by omega) upper G cycle
    · exact False.elim (noOdd cycle)
    · exact path_from_cycle (by omega) (by omega) G cycle
    · exact PathCycleLongCycle.even_adverse_cycle_forces_path (by omega) lower upper many
        G H covers noOdd cycle

/-- The upper bound actually targeted by the current tail-return work:
m>=6, max(14,m+2)<=u<=2m+1, and N>=max(2u-1,2m+floor(u/2)).
The conclusion is an actual simple path on u vertices. No external
Ramsey statement, path, cycle, prepared window, or finite verifier
correctness is supplied as a hypothesis. Coverage of all eventual #556
call sites is a separate obligation. -/
theorem path_cycle_upper {N m u : Nat} (six : 6≤m) (fourteen : 14≤u)
    (lower : m+2≤u) (upper : u≤2*m+1)
    (many : 2*u-1≤N) (coupled : 2*m+u/2≤N)
    (G H : Graph N) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1)) : HasPath G u := by
  let q := u/2-1
  have qSix : 6≤q := by dsimp [q];omega
  have short : 2*q+2≤2*m+1 := by dsimp [q];omega
  have stock : (2*m+1)+q≤N := by dsimp [q];omega
  rcases PathCycleWindow.long_or_wanted_cycle qSix short stock H G
    (fun x y h => (covers x y h).symm) with long | ⟨k,hk,vertices,injective,rim⟩
  · exact path_of_long_monochromatic_cycle (by omega) lower upper many G H covers noOdd long.symm
  · have actual : ContainsExact G k := ⟨vertices,injective,rim⟩
    by_cases fits : u≤k
    · exact path_from_cycle (by omega) fits G actual
    · have length : k=u-1 := by dsimp [q] at hk;omega
      rw [length] at actual
      exact predecessor_cycle_forces_path (by omega) lower many G H covers noOdd actual

#print axioms Erdos556External.PathCycleUsedDomain.path_cycle_upper

/-- Bool formulation with the same vertex-count and diagonal convention
as ExternalRequirements, restricted to the domain actually proved here. -/
theorem bool_path_cycle_upper {m u N : Nat} (six : 6≤m) (fourteen : 14≤u)
    (lower : m+2≤u) (upper : u≤2*m+1)
    (many : max (2*u-1) (2*m+u/2)≤N)
    (colour : Fin N → Fin N → Bool) (symmetric : ∀ x y,colour x y=colour y x)
    (noOdd : ¬Erdos556.Review.HasCycle (fun x y => colour x y=false) (2*m+1)) :
    Nonempty (Erdos556.OddWindows.Path (fun x y => colour x y=true) u) := by
  let G : Graph N := {
    Adj := fun x y => x≠y ∧ colour x y=true
    symmetric := fun edge => ⟨Ne.symm edge.1,(symmetric _ _).trans edge.2⟩
    loopless := fun x edge => edge.1 rfl }
  let H : Graph N := {
    Adj := fun x y => x≠y ∧ colour x y=false
    symmetric := fun edge => ⟨Ne.symm edge.1,(symmetric _ _).trans edge.2⟩
    loopless := fun x edge => edge.1 rfl }
  have cover : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y := by
    intro x y different
    cases shade : colour x y
    · exact Or.inr ⟨different,shade⟩
    · exact Or.inl ⟨different,shade⟩
  have absent : ¬ContainsExact H (2*m+1) := by
    rintro ⟨vertices,injective,rim⟩
    apply noOdd
    exact ⟨vertices,injective,fun i => (rim i).2⟩
  obtain ⟨path⟩ := path_cycle_upper six fourteen lower upper
    (Nat.le_trans (Nat.le_max_left _ _) many) (Nat.le_trans (Nat.le_max_right _ _) many)
    G H cover absent
  exact ⟨⟨path.vertex,path.injective,fun i => (path.step i).2⟩⟩

/-- Actual domain transport needed by the J consumer. No FLPS theorem
is supplied; an actual wanted-colour path is recruited inside the given
injective list. No cycles in either graph, even cycles in particular,
are silently excluded. Only the stated adverse odd-cycle exclusion is
used, here implied by monochromatic-cycle absence in the actual graph. -/
theorem path_on_actual_list {N m u : Nat} (six : 6≤m) (fourteen : 14≤u)
    (lower : m+2≤u) (upper : u≤2*m+1)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (many : max (2*u-1) (2*m+u/2)≤vertices.length)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (wanted other : Fin 3)
    (palette : ∀ x∈vertices,∀ y∈vertices,x≠y → colour x y=wanted ∨ colour x y=other)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∃ actual : Erdos556.OddWindows.Path (fun x y => colour x y=wanted) u,
      ∀ i,actual.vertex i∈vertices := by
  obtain ⟨path⟩ := bool_path_cycle_upper six fourteen lower upper many
    (BoolDomainTransport.matrix vertices colour wanted)
    (BoolDomainTransport.matrix_symmetric vertices colour symmetric wanted)
    (fun cycle => cycleFree (BoolDomainTransport.lift_false_cycle (by omega)
      vertices distinct colour wanted other palette cycle))
  exact BoolDomainTransport.lift_true_path vertices distinct colour wanted path

#print axioms Erdos556External.PathCycleUsedDomain.path_on_actual_list

end Erdos556External.PathCycleUsedDomain
