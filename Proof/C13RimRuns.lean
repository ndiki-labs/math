module
import all C13RimClosureStructure
import all C13RimPositions

/-! Christian Hissibini, private. A run of ordinary vertices on the rim
lies in one actual closed neighbourhood. The neighbourhood already
contains all universal vertices. -/
namespace Erdos556External.C13RimRuns

open SimpleGraph C13RimClosureStructure
open scoped Classical
set_option autoImplicit false

noncomputable def hood (G : SimpleGraph (Fin 12)) (v : Fin 12) : Finset (Fin 12) :=
  insert v (G.neighborFinset v)

theorem run_hoods (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (rim : ∀ i : Fin 12,G.Adj i (i+1))
    (triangles : ∀ i : Fin 12,5≤({w : Fin 12 | G.Adj i w ∧ G.Adj (i+1) w} : Set (Fin 12)).ncard)
    {size : Nat} (positive : 0<size) (cap : size≤12) (a : Fin 12)
    (ordinary : ∀ j : Fin size,a+⟨j.val,by have h:=j.isLt;omega⟩∉upper G)
    (j : Fin size) : hood G (a+⟨j.val,by have h:=j.isLt;omega⟩)=hood G a := by
  classical
  let A := upper G
  let atPos (j : Fin size) := a+(⟨j.val,by have := j.isLt;omega⟩ : Fin 12)
  have atZero : atPos ⟨0,positive⟩=a := by simp [atPos]
  have identical (j : Nat) (within : j<size) : hood G (atPos ⟨j,within⟩)=hood G a := by
    induction j with
    | zero => rw [atZero]
    | succ j ih =>
      have jFit : j<size := by omega
      let r := atPos ⟨j,jFit⟩
      let s := atPos ⟨j+1,within⟩
      have succ : r+1=s := by
        have inside : (⟨j,by omega⟩ : Fin 12)+1=⟨j+1,by omega⟩ := by
          apply Fin.ext
          change (j+1)%12=j+1
          exact Nat.mod_eq_of_lt (by omega)
        change a+(⟨j,by omega⟩ : Fin 12)+1=a+⟨j+1,by omega⟩
        rw [add_assoc,inside]
      have rLow : r∉A := ordinary ⟨j,jFit⟩
      have sLow : s∉A := ordinary ⟨j+1,within⟩
      have neighbours := closed_neighbours_match G (rim r)
        (lower_degree G minimum r rLow)
        (lower_degree G minimum (r+1) (by rwa [succ])) (triangles r)
      change hood G r=hood G (r+1) at neighbours
      rw [succ] at neighbours
      exact neighbours.symm.trans (ih jFit)
  exact identical j.val j.isLt

theorem run_capacity (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (rim : ∀ i : Fin 12,G.Adj i (i+1))
    (triangles : ∀ i : Fin 12,5≤({w : Fin 12 | G.Adj i w ∧ G.Adj (i+1) w} : Set (Fin 12)).ncard)
    {size : Nat} (positive : 0<size) (cap : size≤12) (a : Fin 12)
    (ordinary : ∀ j : Fin size,a+⟨j.val,by have h:=j.isLt;omega⟩∉upper G) :
    size≤7-(upper G).card := by
  classical
  let A := upper G
  let atPos (j : Fin size) := a+(⟨j.val,by have := j.isLt;omega⟩ : Fin 12)
  have atZero : atPos ⟨0,positive⟩=a := by simp [atPos]
  have aOrdinary : a∉A := by
    have h := ordinary ⟨0,positive⟩
    change atPos ⟨0,positive⟩∉A at h
    rwa [atZero] at h
  let S := hood G a \ A
  have atMem (j : Fin size) : atPos j∈S := by
    refine Finset.mem_sdiff.mpr ⟨?_,ordinary j⟩
    have same : hood G (atPos j)=hood G a := run_hoods G minimum rim triangles positive cap a ordinary j
    rw [←same]
    exact Finset.mem_insert_self _ _
  have once : Function.Injective atPos := by
    intro x y eq
    have same := add_left_cancel eq
    exact Fin.ext (congrArg (fun k : Fin 12=>k.val) same)
  let pack (j : Fin size) : ↥S := ⟨atPos j,atMem j⟩
  have bound := Fintype.card_le_of_injective pack (fun x y same=>once (congrArg Subtype.val same))
  rw [Fintype.card_fin,Fintype.card_coe] at bound
  have all : A⊆hood G a := by
    intro w member
    apply Finset.mem_insert_of_mem
    exact (G.mem_neighborFinset a w).mpr
      (upper_universal G minimum closed w member a (fun eq=>aOrdinary (eq ▸ member))).symm
  have cardHood : (hood G a).card=7 := by
    unfold hood
    rw [Finset.card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree,lower_degree G minimum a aOrdinary]
  unfold S at bound
  rw [Finset.card_sdiff_of_subset all,cardHood] at bound
  exact bound

theorem two_are_opposite (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (rim : ∀ i : Fin 12,G.Adj i (i+1))
    (triangles : ∀ i : Fin 12,5≤({w : Fin 12 | G.Adj i w ∧ G.Adj (i+1) w} : Set (Fin 12)).ncard)
    (two : (upper G).card=2) : ∃ a : Fin 12,upper G={a,a+6} := by
  obtain ⟨a,b,ne,listed⟩ := Finset.card_eq_two.mp two
  by_cases opposite : b=a+6
  · exact ⟨a,opposite ▸ listed⟩
  obtain ⟨i,segment⟩ := C13RimPositions.six_away a b ne opposite
  have bound := run_capacity G minimum closed rim triangles (size:=6) (by decide) (by decide) i (by
    intro j
    have pair := segment j
    rw [listed]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact pair)
  rw [two] at bound
  omega

theorem upper_not_empty (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (rim : ∀ i : Fin 12,G.Adj i (i+1))
    (triangles : ∀ i : Fin 12,5≤({w : Fin 12 | G.Adj i w ∧ G.Adj (i+1) w} : Set (Fin 12)).ncard) :
    (upper G).card≠0 := by
  intro zero
  have empty := Finset.card_eq_zero.mp zero
  have bound := run_capacity G minimum closed rim triangles (size:=8) (by decide) (by decide) 0 (by simp [empty])
  rw [zero] at bound
  omega

#print axioms run_capacity
#print axioms two_are_opposite
#print axioms upper_not_empty
end Erdos556External.C13RimRuns
