module
import all Erdos556External.PathCycleUsedDomain
import all Erdos556External.MaximalMatching
import Mathlib.Data.List.FinRange

/-! Private R68 candidate, Christian Hissibini. Necessary repair of the
exact USED path/cycle domain; the full FLPS formula is not claimed.
The short predecessor branch recruits an actual exterior matching and
uses the accepted matching return. No path/matching is supplied.
Selected consumer CoupledOddBand291 remains OPEN. -/
namespace Erdos556External.CoupledShortPath291
open RamseyC9 ExteriorBlockReduction PathCyclePrimitives Erdos556
open CommonNeighbourPools DistinctRepresentatives MatchingStitch
set_option autoImplicit false

noncomputable def matrix {N : Nat} (H : Graph N) : Erdos556.EdgeColouring N := by
  classical
  exact fun x y => if H.Adj x y then 0 else 1

theorem matrix_symmetric {N : Nat} (H : Graph N) : ∀ x y,matrix H x y=matrix H y x := by
  classical
  intro x y
  have swap : H.Adj x y ↔ H.Adj y x := ⟨H.symmetric,H.symmetric⟩
  simp only [matrix,swap]

private theorem next_different {k : Nat} (two : 2≤k) (i : Fin k) : i≠next i := by
  intro same
  have values := congrArg (fun j : Fin k => j.val) same
  change i.val=(i.val+1)%k at values
  have bound := i.isLt
  by_cases before : i.val+1<k
  · rw [Nat.mod_eq_of_lt before] at values;omega
  · have last : i.val+1=k := by omega
    rw [last,Nat.mod_self] at values;omega

theorem matrix_cycle_impossible {N m u : Nat} (two : 2≤m) (pathTwo : 2≤u)
    (pathUpper : u≤2*m+1) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noPath : ¬HasPath G u) (noOdd : ¬ContainsExact H (2*m+1)) :
    ¬MonochromaticCycle (2*m+1) (matrix H) := by
  classical
  rintro ⟨v,vi,c,rim⟩
  by_cases adverse : c=0
  · apply noOdd
    refine ⟨v,vi,?_⟩
    intro i
    change H.Adj (v i) (v (next i))
    have edge := rim i
    rw [adverse] at edge
    simpa [matrix] using edge
  by_cases wanted : c=1
  · apply noPath
    apply path_from_cycle pathTwo pathUpper G
    refine ⟨v,vi,?_⟩
    intro i
    change G.Adj (v i) (v (next i))
    have edge := rim i
    rw [wanted] at edge
    have absent : ¬H.Adj (v i) (v (next i)) := by simpa [matrix] using edge
    exact (covers _ _ (fun same => next_different (by omega) i (vi same))).resolve_right absent
  · have edge := rim ⟨0,by omega⟩
    dsimp only [matrix] at edge
    split at edge
    · exact adverse edge.symm
    · exact wanted edge.symm

theorem predecessor_short_forces_path {N m u : Nat} (six : 6≤m) (twentySix : 26≤u)
    (short : u≤m+1) (room : 4*m+9≤5*u)
    (many : 2*u-1≤N) (coupled : 2*m+u/2≤N)
    (G H : Graph N) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1)) (actual : ContainsExact G (u-1)) :
    HasPath G u := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨cycle,injective,rim⟩ := actual
  let E := MaximalCycleRecruitment.exterior cycle
  obtain ⟨distinct,total,outside⟩ := PathCycleWindow.canonical_exterior_data cycle injective
  change E.Nodup at distinct
  change u-1+E.length=N at total
  let family := List.ofFn cycle
  have familyDistinct : family.Nodup := List.nodup_ofFn.mpr injective
  have familySize : family.length=u-1 := List.length_ofFn
  have apart : ∀ w∈family,∀ x∈E,w≠x := by
    intro w hw x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact (outside x hx i).symm
  have cut : ∀ w∈family,∀ x∈E,H.Adj w x := by
    intro w hw x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    have different := (outside x hx i).symm
    exact (covers _ _ different).resolve_left
      (no_outside_contact (by omega) G cycle injective rim absent x (fun j => (outside x hx j).symm) i)
  let d := 2*m+3-2*u
  have numerical : 1≤d ∧ d+1≤(u-1)/2 ∧ u+2*(d-1)≤E.length ∧
      (u-1)+d+12≤E.length ∧ 2*(u-1)+d=2*m+1 := by
    dsimp only [d];omega
  obtain ⟨pairs,valid,maximal⟩ := MaximalMatching.maximum H.Adj E
  have enough : d≤pairs.length := by
    apply Nat.le_of_not_lt
    intro small
    let free := available E (endpoints pairs)
    have freeDistinct : free.Nodup := distinct.filter _
    have freeInside : free⊆E := fun x hx => ((mem_available x E _).mp hx).1
    have noEdges := MaximalMatching.remainder_no_edges H.Adj E pairs valid maximal
    have budget := available_budget E (endpoints pairs) distinct
    change E.length≤free.length+(endpoints pairs).length at budget
    have count := endpoints_length pairs
    have freeEnough : u≤free.length := by omega
    let labels := BoolDomainTransport.label free
    have labelsIn : ∀ i,labels i∈free := fun _ => List.getElem_mem _
    have labelsDistinct : Function.Injective labels := BoolDomainTransport.label_injective free freeDistinct
    apply absent
    apply path_from_clique (by omega) freeEnough G labels labelsDistinct
    intro i j different
    have actualDifferent : labels i≠labels j := fun same => different (labelsDistinct same)
    exact (covers _ _ actualDifferent).resolve_right
      (noEdges _ (labelsIn i) _ (labelsIn j) actualDifferent)
  obtain ⟨trimmed,size⟩ := MaximalMatching.truncate H.Adj E pairs valid d enough
  let selected := pairs.take d
  let colour := matrix H
  have cutShade : ∀ w∈family,∀ x∈E,colour w x=0 := by
    intro w hw x hx
    simp only [colour,matrix,if_pos (cut w hw x hx)]
  have edges : ∀ p∈selected,colour p.1 p.2=0 := by
    intro p hp
    simp only [colour,matrix,if_pos (trimmed.2.2 p hp)]
  have codegrees : ∀ x∈endpoints selected,∀ y∈endpoints selected,
      (u-1)/2≤(common family colour 0 x y).length := by
    intro x hx y hy
    have xIn := trimmed.2.1 hx
    have yIn := trimmed.2.1 hy
    have subset : family⊆common family colour 0 x y := by
      intro w hw
      apply (mem_common _ _ _ _ _ _).mpr
      exact ⟨hw,(matrix_symmetric H x w).trans (cutShade w hw x xIn),
        (matrix_symmetric H y w).trans (cutShade w hw y yIn)⟩
    have count := familyDistinct.length_le_of_subset subset
    omega
  have degree : ∀ w∈family,E.length≤(neighbours E colour 0 w).length+6 := by
    intro w hw
    have count : (neighbours E colour 0 w).length=E.length := by
      unfold neighbours
      rw [List.filter_eq_self.mpr (by intro x hx;exact decide_eq_true (cutShade w hw x hx))]
    omega
  have impossible := matrix_cycle_impossible (by omega) (by omega) (by omega)
    G H covers absent noOdd
  apply impossible
  exact MatchingReturn.cycle_from_matching numerical.1 numerical.2.2.2.2 numerical.2.1
    E family selected distinct familyDistinct familySize size trimmed.1 trimmed.2.1
    colour (matrix_symmetric H) 0 apart edges codegrees degree numerical.2.2.2.1

#check predecessor_short_forces_path
#print axioms predecessor_short_forces_path

theorem even_adverse_short_forces_path {N m u : Nat} (two : 2≤m) (pathTwo : 2≤u)
    (short : u≤m+1) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1)) (actual : ContainsExact H (2*m+2)) : HasPath G u := by
  classical
  apply Classical.byContradiction
  intro absent
  have noWantedOdd : ¬ContainsExact G (2*m+1) := by
    intro cycle
    exact absent (path_from_cycle pathTwo (by omega) G cycle)
  have actual' : ContainsExact H (2*(m+1)) := by simpa [Nat.mul_add] using actual
  obtain ⟨cycle,injective,rim⟩ := actual'
  let index := fun i : Fin (m+1) => (⟨2*i.val,by have := i.isLt;omega⟩ : Fin (2*(m+1)))
  have indexDistinct : Function.Injective index := by
    intro i j same
    have values := congrArg (fun k : Fin (2*(m+1)) => k.val) same
    change 2*i.val=2*j.val at values
    exact Fin.ext (by omega)
  let P := cycle ∘ index
  have clique : ∀ i j,i≠j → G.Adj (P i) (P j) := by
    intro i j different
    have diff : index i≠index j := fun same => different (indexDistinct same)
    have parity : (index i).val%2=(index j).val%2 := by dsimp only [index];omega
    exact (EvenCycleParity.parity_cliques_of_even_cycle (r:=m+1) (by omega) H G cycle injective rim
      (fun i j hij => (covers _ _ (fun same => hij (injective same))).symm)
      (by simpa [Nat.mul_add] using noOdd)
      (by simpa [Nat.mul_add] using noWantedOdd) _ _ diff parity).2
  exact absent (path_from_clique pathTwo short G P (injective.comp indexDistinct) clique)

theorem path_of_long_monochromatic_cycle {N m u : Nat} (six : 6≤m) (twentySix : 26≤u)
    (upper : u≤2*m+1) (room : 4*m+9≤5*u) (many : 2*u-1≤N)
    (G H : Graph N) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1))
    (long : G.HasCycleAtLeast (2*m+1) ∨ H.HasCycleAtLeast (2*m+1)) : HasPath G u := by
  by_cases longer : m+2≤u
  · exact PathCycleUsedDomain.path_of_long_monochromatic_cycle (by omega) longer upper many G H covers noOdd long
  rcases long with ⟨k,hk,vertices,injective,rim⟩ | ⟨k,hk,vertices,injective,rim⟩
  · exact path_from_cycle (by omega) (by omega) G ⟨vertices,injective,rim⟩
  · have actual : ContainsExact H k := ⟨vertices,injective,rim⟩
    rcases ConsecutiveCycleDescent.pair_from_long_cycle (by omega) G H covers hk (Or.inr actual) with
      (cycle | cycle) | cycle | cycle
    · exact path_from_cycle (by omega) upper G cycle
    · exact False.elim (noOdd cycle)
    · exact path_from_cycle (by omega) (by omega) G cycle
    · exact even_adverse_short_forces_path (by omega) (by omega) (by omega) G H covers noOdd cycle

/-- The needed extension, not the full FLPS formula: u counts vertices. -/
theorem path_cycle_upper {N m u : Nat} (six : 6≤m) (twentySix : 26≤u)
    (upper : u≤2*m+1) (room : 4*m+9≤5*u)
    (many : 2*u-1≤N) (coupled : 2*m+u/2≤N)
    (G H : Graph N) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noOdd : ¬ContainsExact H (2*m+1)) : HasPath G u := by
  by_cases longer : m+2≤u
  · exact PathCycleUsedDomain.path_cycle_upper six (by omega) longer upper many coupled G H covers noOdd
  let q := u/2-1
  have qSix : 6≤q := by dsimp only [q];omega
  have short : 2*q+2≤2*m+1 := by dsimp only [q];omega
  have stock : (2*m+1)+q≤N := by dsimp only [q];omega
  rcases PathCycleWindow.long_or_wanted_cycle qSix short stock H G
    (fun x y h => (covers x y h).symm) with long | ⟨k,hk,vertices,injective,rim⟩
  · exact path_of_long_monochromatic_cycle six twentySix upper room many G H covers noOdd long.symm
  · have actual : ContainsExact G k := ⟨vertices,injective,rim⟩
    by_cases fits : u≤k
    · exact path_from_cycle (by omega) fits G actual
    · have length : k=u-1 := by dsimp only [q] at hk;omega
      rw [length] at actual
      exact predecessor_short_forces_path six twentySix (by omega) room many coupled G H covers noOdd actual

theorem bool_path_cycle_upper {m u N : Nat} (six : 6≤m) (twentySix : 26≤u)
    (upper : u≤2*m+1) (room : 4*m+9≤5*u)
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
    exact noOdd ⟨vertices,injective,fun i => (rim i).2⟩
  obtain ⟨path⟩ := path_cycle_upper six twentySix upper room
    (Nat.le_trans (Nat.le_max_left _ _) many) (Nat.le_trans (Nat.le_max_right _ _) many) G H cover absent
  exact ⟨⟨path.vertex,path.injective,fun i => (path.step i).2⟩⟩

theorem path_on_actual_list {N m u : Nat} (six : 6≤m) (twentySix : 26≤u)
    (upper : u≤2*m+1) (room : 4*m+9≤5*u)
    (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (many : max (2*u-1) (2*m+u/2)≤vertices.length)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (wanted other : Fin 3)
    (palette : ∀ x∈vertices,∀ y∈vertices,x≠y → colour x y=wanted ∨ colour x y=other)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ actual : Erdos556.OddWindows.Path (fun x y => colour x y=wanted) u,
      ∀ i,actual.vertex i∈vertices := by
  obtain ⟨path⟩ := bool_path_cycle_upper six twentySix upper room many
    (BoolDomainTransport.matrix vertices colour wanted)
    (BoolDomainTransport.matrix_symmetric vertices colour symmetric wanted)
    (fun cycle => cycleFree (BoolDomainTransport.lift_false_cycle (by omega)
      vertices distinct colour wanted other palette cycle))
  exact BoolDomainTransport.lift_true_path vertices distinct colour wanted path

#check path_cycle_upper
#print axioms path_cycle_upper
#check path_on_actual_list
#print axioms path_on_actual_list
end Erdos556External.CoupledShortPath291
