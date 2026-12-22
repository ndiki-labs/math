module
import all C5ExteriorDissociation

/-! Use the exterior matching budget on the small number of zero rows.
    This excludes zero or one zero row at a degree-six anchor, and zero
    zero rows at a degree-seven anchor. -/
namespace Erdos556External.C5LowDegreeExteriorProfiles

open RamseyC12 C12ShortCircumference
open C5NeighbourhoodBudget C5NeighbourhoodReserve C5ArrangeMatching

set_option autoImplicit false

private def outerCap (d z q t : Nat) : Nat :=
  (16-d-z)*z+(16-d-z-q-t)+z*(z-1)/2

private def ceiling (d z i q t : Nat) : Nat :=
  d+(d-i)+outerCap d z q t+(16-d-z-q-t)+2*q+i*t

private def row (d z i q t : Nat) : Bool :=
  decide (¬ C5HighDegreeBudget.fits d z i q t ∨
    ¬ (3*(q+t)+2*(16-d-z-q-t)≤21) ∨ ceiling d z i q t < 46)

private def table (d z : Nat) : Bool :=
  (List.range 11).all fun i =>
    (List.range 11).all fun q =>
      (List.range 11).all fun t => row d z i q t

private theorem checked6zero : table 6 0 = true := by decide +kernel
private theorem checked6one : table 6 1 = true := by decide +kernel
private theorem checked7zero : table 7 0 = true := by decide +kernel

private theorem strict (d z i q t : Nat) (small : d=6 ∧ z≤1 ∨ d=7 ∧ z=0)
    (fits : C5HighDegreeBudget.fits d z i q t)
    (outside : 3*(q+t)+2*(16-d-z-q-t)≤21) : ceiling d z i q t < 46 := by
  have lo : 6≤d := by rcases small with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have hi : d≤7 := by rcases small with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have iBound := fits.1
  have eBound := fits.2.1
  have all : table d z = true := by
    rcases small with ⟨rfl,h⟩|⟨rfl,rfl⟩
    · by_cases zero : z=0
      · simpa [zero] using checked6zero
      have one : z=1 := by omega
      simpa [one] using checked6one
    · exact checked7zero
  have isRow := List.all_eq_true.mp all i (List.mem_range.mpr (by omega))
  have isPair := List.all_eq_true.mp isRow q (List.mem_range.mpr (by omega))
  have verified := List.all_eq_true.mp isPair t (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true verified).resolve_left (fun h => h fits)
    |>.resolve_left (fun h => h outside)

theorem excludes_small_zero_rows (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (small : (G.degree v=6 ∧ (zeroRows G v).card≤1) ∨
      (G.degree v=7 ∧ (zeroRows G v).card=0)) : False := by
  classical
  let d := G.degree v
  let Z := zeroRows G v
  let I := isolates G v
  let A := active G v
  let Q := twice G v
  let T := largeRows G v
  let E := exterior G v
  let L := singleRows G v
  let M := multiple G v
  obtain ⟨fits, _, total, inside, _, _, outer, singles⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits d Z.card I.card Q.card T.card at fits
  change G.edgeCount ≤ d + G.edgeCountIn A.toList + G.edgeCountIn E.toList +
    L.card + 2*Q.card + I.card*T.card at total
  change G.edgeCountIn A.toList ≤ d-I.card at inside
  change E.card=16-d at outer
  change L.card=16-d-Z.card-Q.card-T.card at singles
  have outside := C5ExteriorSingles.exterior_cap G v avoid
  change G.edgeCountIn E.toList ≤ (E.card-Z.card)*Z.card + L.card +
    Z.card*(Z.card-1)/2 at outside
  rw [outer, singles] at outside
  have shape : E = (Finset.univ.erase v) \ near G v := by
    ext x
    simp [E, exterior, Finset.mem_sdiff, Finset.mem_erase, not_or]
  have tIn : T ⊆ M := by
    intro x hx
    unfold T largeRows at hx
    rw [←shape] at hx
    obtain ⟨inE,count⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨inE, by omega⟩
  have mSize := Finset.card_sdiff_add_card_eq_card tIn
  change Q.card+T.card=M.card at mSize
  have matched := C5ExteriorDissociation.exterior_matching_budget G v avoid noMatching
  change 3*M.card+2*L.card≤21 at matched
  rw [←mSize, singles] at matched
  have sumBound : G.edgeCount≤ceiling d Z.card I.card Q.card T.card := by
    unfold ceiling outerCap
    rw [singles] at total
    omega
  have strictCap := strict d Z.card I.card Q.card T.card small fits matched
  omega

theorem degree_six_has_two_zero_rows (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (six : G.degree v=6) : 2 ≤ (zeroRows G v).card := by
  by_contra! few
  exact excludes_small_zero_rows G v avoid dense noMatching (.inl ⟨six, by omega⟩)

theorem degree_seven_has_a_zero_row (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (seven : G.degree v=7) : 1 ≤ (zeroRows G v).card := by
  by_contra! few
  exact excludes_small_zero_rows G v avoid dense noMatching (.inr ⟨seven, by omega⟩)

#print axioms degree_six_has_two_zero_rows
#print axioms degree_seven_has_a_zero_row
end Erdos556External.C5LowDegreeExteriorProfiles
