module
import all Erdos556External.RedReservoirCycle
import all Erdos556External.CliqueInsertionCaps

/-! Private #556, Christian Hissibini.
r85 raccord through T: recruit the real remainder T\X after proving
|X|<ell by an actual D,W,X cycle. Its two green W-neighbours are derived
from the actual red-green cut, not supplied as new assumptions.
-/
namespace Erdos556External.RedReservoirCaps

open Erdos556 CommonNeighbourPools CliqueInsertionCaps

theorem high_count_lt {N ell : Nat} (positive : 0 < ell)
    (D W T : List (Fin N)) (distinctD : D.Nodup) (distinctW : W.Nodup) (distinctT : T.Nodup)
    (apart : ∀ d ∈ D,∀ w ∈ W,d ≠ w)
    (outsideD : ∀ x ∈ T,∀ d ∈ D,x ≠ d) (outsideW : ∀ x ∈ T,∀ w ∈ W,x ≠ w)
    (dRoom : ell+1 ≤ D.length) (wRoom : 2*ell ≤ W.length)
    (balance : W.length-2*ell ≤ D.length-ell)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red : Fin 3)
    (clique : ∀ d ∈ D,∀ e ∈ D,d ≠ e → colour d e=red)
    (cut : ∀ d ∈ D,∀ w ∈ W,colour d w=red)
    (cycleFree : ¬ MonochromaticCycle (D.length+W.length+ell) colour) :
    (high W T colour red ell).length < ell := by
  apply Nat.lt_of_not_ge
  intro many
  let chosen := (high W T colour red ell).take ell
  have size : chosen.length=ell := by simp only [chosen,List.length_take,Nat.min_eq_left many]
  have highDistinct : (high W T colour red ell).Nodup := distinctT.filter _
  have chosenDistinct : chosen.Nodup := highDistinct.take
  let X : Fin ell → Fin N := fun i => chosen[i.val]'(by omega)
  have xi : Function.Injective X := by
    intro i j same
    exact Fin.ext (chosenDistinct.eq_of_getElem_eq (by omega) (by omega) same)
  have info : ∀ i,X i ∈ T ∧ 2*ell ≤ (neighbours W colour red (X i)).length := by
    intro i
    have member : X i ∈ high W T colour red ell :=
      List.mem_of_mem_take (List.getElem_mem (by omega : i.val < chosen.length))
    exact ⟨(List.mem_filter.mp member).1,of_decide_eq_true (List.mem_filter.mp member).2⟩
  exact cycleFree (RedReservoirCycle.cycle positive D W distinctD distinctW apart dRoom wRoom balance
    X xi (fun i => outsideD _ (info i).1) (fun i => outsideW _ (info i).1)
    colour symmetric red clique cut (fun i => (info i).2))

theorem actual_green_remainder {N ell : Nat} (positive : 0 < ell)
    (D W T : List (Fin N)) (distinctD : D.Nodup) (distinctW : W.Nodup) (distinctT : T.Nodup)
    (apart : ∀ d ∈ D,∀ w ∈ W,d ≠ w)
    (outsideD : ∀ x ∈ T,∀ d ∈ D,x ≠ d) (outsideW : ∀ x ∈ T,∀ w ∈ W,x ≠ w)
    (dRoom : ell+1 ≤ D.length) (wRoom : 2*ell+1 ≤ W.length)
    (balance : W.length-2*ell ≤ D.length-ell)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (palette : ∀ x ∈ T,∀ w ∈ W,colour x w=red ∨ colour x w=green)
    (clique : ∀ d ∈ D,∀ e ∈ D,d ≠ e → colour d e=red)
    (cut : ∀ d ∈ D,∀ w ∈ W,colour d w=red)
    (cycleFree : ¬ MonochromaticCycle (D.length+W.length+ell) colour) :
    ∃ rest : List (Fin N),rest.Nodup ∧ rest ⊆ T ∧ T.length ≤ rest.length+(ell-1) ∧
      ∀ x ∈ rest,2 ≤ (neighbours W colour green x).length := by
  have few := high_count_lt positive D W T distinctD distinctW distinctT apart outsideD outsideW
    dRoom (by omega) balance colour symmetric red clique cut cycleFree
  let rest := DistinctRepresentatives.available T (high W T colour red ell)
  have info : ∀ x ∈ rest,x ∈ T ∧ x ∉ high W T colour red ell :=
    fun x hx => (DistinctRepresentatives.mem_available x T _).mp hx
  have budget := DistinctRepresentatives.available_budget T (high W T colour red ell) distinctT
  change T.length ≤ rest.length+(high W T colour red ell).length at budget
  refine ⟨rest,distinctT.filter _,fun x hx => (info x hx).1,by omega,?_⟩
  intro x hx
  have notHigh : ¬ 2*ell ≤ (neighbours W colour red x).length := by
    intro rich
    exact (info x hx).2 (List.mem_filter.mpr ⟨(info x hx).1,decide_eq_true rich⟩)
  have complementary := two_colour_degrees W colour red green different x (palette x (info x hx).1)
  omega

#check high_count_lt
#print axioms high_count_lt
#check actual_green_remainder
#print axioms actual_green_remainder

end Erdos556External.RedReservoirCaps
