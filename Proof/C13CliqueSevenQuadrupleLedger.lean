module
import all C13CliqueSevenTripleTypes

/-! Christian Hissibini, private. At most two four-neighbor rows
survive the explicit shorter paths of the shortest long return. -/
namespace Erdos556External.C13CliqueSevenQuadrupleLedger

open RamseyC12 C13CliqueRestrictedEar C13CliqueSevenOffRows C13CliqueSevenBandPaths
open C13CliqueSevenPairCertificates C13CliqueSevenTripleTypes
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

noncomputable def left (M : Shortest G f 5) (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter (fun z=>slots M z={0,1,2,M.length})

noncomputable def center (M : Shortest G f 5) (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter (fun z=>slots M z={0,1,M.length-1,M.length})

noncomputable def right (M : Shortest G f 5) (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter (fun z=>slots M z={0,M.length-2,M.length-1,M.length})

noncomputable def all (M : Shortest G f 5) (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter (fun z=>(slots M z).card=4)

theorem matches_left {M : Shortest G f 5} {W : Finset (Fin n)} {x : Fin n} (hx : x∈left M W) :
    Matches M x .leftQuad := by
  classical
  have profile := (Finset.mem_filter.mp hx).2
  intro j hj
  simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rw [profile] <;> simp [bandIndex]

theorem matches_center {M : Shortest G f 5} {W : Finset (Fin n)} {x : Fin n} (hx : x∈center M W) :
    Matches M x .centerQuad := by
  classical
  have profile := (Finset.mem_filter.mp hx).2
  intro j hj
  simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rw [profile] <;> simp [bandIndex]

theorem matches_right {M : Shortest G f 5} {W : Finset (Fin n)} {x : Fin n} (hx : x∈right M W) :
    Matches M x .rightQuad := by
  classical
  have profile := (Finset.mem_filter.mp hx).2
  intro j hj
  simp only [bandSlots,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rw [profile] <;> simp [bandIndex]

private theorem card_cover (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    (all M W).card≤(left M W).card+(center M W).card+(right M W).card := by
  classical
  have sub : all M W⊆(left M W∪center M W)∪right M W := by
    intro x hx
    obtain ⟨xW,four⟩ := Finset.mem_filter.mp hx
    have options := quadruple M long (out x xW) (off x xW) (by rw [four])
    rcases options with l|c|r
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xW,l⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xW,c⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xW,r⟩)
  have cap := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have p := Finset.card_union_le (left M W) (center M W)
  omega

theorem at_most (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    (all M W).card≤2 ∧
    (left M W=∅ ∨ right M W=∅ → (all M W).card≤1) ∧
    (2≤(all M W).card → (left M W).Nonempty ∧ (right M W).Nonempty) := by
  classical
  have onLeft : (left M W).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have xW := Finset.mem_of_mem_filter x hx
    have yW := Finset.mem_of_mem_filter y hy
    exact incompatible leftQuadUnique M long (out x xW) (out y yW) (off x xW) (off y yW)
      (matches_left hx) (matches_left hy)
  have onCenter : (center M W).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have xW := Finset.mem_of_mem_filter x hx
    have yW := Finset.mem_of_mem_filter y hy
    exact incompatible centerQuadUnique M long (out x xW) (out y yW) (off x xW) (off y yW)
      (matches_center hx) (matches_center hy)
  have onRight : (right M W).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have xW := Finset.mem_of_mem_filter x hx
    have yW := Finset.mem_of_mem_filter y hy
    exact incompatible rightQuadUnique M long (out x xW) (out y yW) (off x xW) (off y yW)
      (matches_right hx) (matches_right hy)
  have count := card_cover M long W out off
  have nearEmpty : (left M W).Nonempty ∨ (right M W).Nonempty → center M W=∅ := by
    intro some
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have yW := Finset.mem_of_mem_filter y hy
    rcases some with ⟨x,hx⟩|⟨x,hx⟩
    · have xW := Finset.mem_of_mem_filter x hx
      have eq := incompatible leftCenter M long (out x xW) (out y yW) (off x xW) (off y yW)
        (matches_left hx) (matches_center hy)
      have n : M.length-1∈slots M y := by
        rw [(Finset.mem_filter.mp hy).2]
        simp
      have none : M.length-1∉slots M x := by
        rw [(Finset.mem_filter.mp hx).2]
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      exact none (eq.symm ▸ n)
    have xW := Finset.mem_of_mem_filter x hx
    have eq := incompatible rightCenter M long (out x xW) (out y yW) (off x xW) (off y yW)
      (matches_right hx) (matches_center hy)
    have n : 1∈slots M y := by rw [(Finset.mem_filter.mp hy).2];simp
    have none : 1∉slots M x := by
      rw [(Finset.mem_filter.mp hx).2]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    exact none (eq.symm ▸ n)
  have weaker : left M W=∅ ∨ right M W=∅ → (all M W).card≤1 := by
    intro shape
    by_cases some : (left M W).Nonempty ∨ (right M W).Nonempty
    · have vanish := nearEmpty some
      rw [vanish,Finset.card_empty] at count
      rcases shape with h|h <;> rw [h,Finset.card_empty] at count <;> omega
    push Not at some
    rw [some.1,some.2,
      Finset.card_empty] at count
    omega
  refine ⟨?_,weaker,?_⟩
  · by_cases some : (left M W).Nonempty ∨ (right M W).Nonempty
    · rw [nearEmpty some,Finset.card_empty] at count
      omega
    push Not at some
    exact (weaker (Or.inl some.1)).trans (by decide)
  intro atLeast
  constructor
  · by_contra! empty
    have h := weaker (Or.inl empty)
    omega
  by_contra! empty
  have h := weaker (Or.inr empty)
  omega

#print axioms at_most
end Erdos556External.C13CliqueSevenQuadrupleLedger
