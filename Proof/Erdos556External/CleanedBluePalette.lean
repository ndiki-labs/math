module
import all Erdos556External.LayerBlueAnchor

/-! Private #556, Christian Hissibini.
r85: after deletion of the unique blue anchor, both sides and every link
to J are red-green. Recover the two REAL filtered sides and their total
loss<=1, rather than replacing the cut by an arbitrary witness view.
-/
namespace Erdos556External.CleanedBluePalette

open Erdos556 BipartiteLayerTransport

theorem remaining_two_colours (red green blue c : Fin 3)
    (rg : red ≠ green) (rb : red ≠ blue) (gb : green ≠ blue) (notBlue : c ≠ blue) :
    c=red ∨ c=green := by
  by_cases r : c=red
  · exact Or.inl r
  by_cases g : c=green
  · exact Or.inr g
  have nr : c.val ≠ red.val := fun eq => r (Fin.ext eq)
  have ng : c.val ≠ green.val := fun eq => g (Fin.ext eq)
  have nb : c.val ≠ blue.val := fun eq => notBlue (Fin.ext eq)
  have drg : red.val ≠ green.val := fun eq => rg (Fin.ext eq)
  have drb : red.val ≠ blue.val := fun eq => rb (Fin.ext eq)
  have dgb : green.val ≠ blue.val := fun eq => gb (Fin.ext eq)
  omega

theorem clean_side_data {N : Nat} (sides : Bool → List (Fin N))
    (distinct : (pool sides).Nodup) (banned : List (Fin N)) (one : banned.length ≤ 1) :
    let clean := fun i => DistinctRepresentatives.available (sides i) banned
    (∀ i,(clean i).Nodup) ∧ (∀ i,clean i ⊆ sides i) ∧
      (∀ i,(sides i).length ≤ (clean i).length+1) ∧
      (pool sides).length ≤ (pool clean).length+1 ∧
      pool clean=DistinctRepresentatives.available (pool sides) banned ∧
      (pool clean).Nodup := by
  classical
  dsimp only
  have each : ∀ i,(sides i).Nodup := by
    intro i
    cases i
    · exact (List.nodup_append.mp distinct).1
    · exact (List.nodup_append.mp distinct).2.1
  have fullEq : pool (fun i => DistinctRepresentatives.available (sides i) banned)=
      DistinctRepresentatives.available (pool sides) banned := by
    simp only [pool,DistinctRepresentatives.available,List.filter_append]
  refine ⟨fun i => (each i).filter _,?_,?_,?_,fullEq,?_⟩
  · intro i x hx
    exact ((DistinctRepresentatives.mem_available x _ _).mp hx).1
  · intro i
    have budget := DistinctRepresentatives.available_budget (sides i) banned (each i)
    omega
  · rw [fullEq]
    have budget := DistinctRepresentatives.available_budget (pool sides) banned distinct
    omega
  · rw [fullEq]
    exact distinct.filter _

theorem cleaned_palettes {N s : Nat} (sides : Bool → List (Fin N)) (banned : List (Fin N))
    (labels : Fin s → Fin N) (colour : EdgeColouring N)
    (red green blue : Fin 3) (rg : red ≠ green) (rb : red ≠ blue) (gb : green ≠ blue)
    (independent : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y ≠ blue)
    (blueFree : ∀ x ∈ DistinctRepresentatives.available (pool sides) banned,∀ j,colour x (labels j) ≠ blue) :
    let clean := fun i => DistinctRepresentatives.available (sides i) banned
    (∀ i,∀ x ∈ clean i,∀ y ∈ clean i,x ≠ y → colour x y=red ∨ colour x y=green) ∧
      ∀ i,∀ x ∈ clean i,∀ j,colour x (labels j)=red ∨ colour x (labels j)=green := by
  have old : ∀ i x,x ∈ DistinctRepresentatives.available (sides i) banned → x ∈ sides i :=
    fun i x hx => ((DistinctRepresentatives.mem_available x _ _).mp hx).1
  have full : ∀ i x,x ∈ DistinctRepresentatives.available (sides i) banned →
      x ∈ DistinctRepresentatives.available (pool sides) banned := by
    intro i x hx
    have facts := (DistinctRepresentatives.mem_available x _ _).mp hx
    apply (DistinctRepresentatives.mem_available x _ _).mpr
    refine ⟨?_,facts.2⟩
    cases i
    · exact List.mem_append_left _ facts.1
    · exact List.mem_append_right _ facts.1
  constructor
  · intro i x hx y hy different
    exact remaining_two_colours red green blue _ rg rb gb
      (independent i x (old i x hx) y (old i y hy) different)
  · intro i x hx j
    exact remaining_two_colours red green blue _ rg rb gb (blueFree x (full i x hx) j)

#check remaining_two_colours
#print axioms remaining_two_colours
#check clean_side_data
#print axioms clean_side_data
#check cleaned_palettes
#print axioms cleaned_palettes

end Erdos556External.CleanedBluePalette
