module
import all Erdos556External.BondyShortening

/-! Private #556, Christian Hissibini.
The high-degree branch of the strict-quarter Bondy induction.
An exterior vertex adjacent to more than half of an actual simple cycle
closes every requested length from three through one more than that cycle.
Named consumer: hamiltonian_strict_quarter in StrictQuarterCycles.
-/
namespace Erdos556External.DenseCycleInsertion
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem cycles_from_majority_contacts {N c : Nat} (G : Graph N)
    (cycle : Fin c → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (v : Fin N) (outside : ∀ i,v ≠ cycle i)
    (majority : c < 2*G.neighbourCountOn cycle v)
    (k : Nat) (three : 3 ≤ k) (upper : k ≤ c+1) : ContainsExact G k := by
  classical
  let A := (List.finRange c).filter (G.neighbourProfile cycle v)
  have nd : A.Nodup := (List.nodup_finRange _).filter _
  have membership {i} : i ∈ A ↔ G.Adj v (cycle i) := by
    simp [A,Graph.neighbourProfile]
  let d := k-2
  have short : d < c := by dsimp only [d];omega
  have shiftInjective : Function.Injective (fun i : Fin c => cycleStep i d) := by
    intro a b same
    apply cycleRotation_injective (⟨d,short⟩ : Fin c)
    simpa only [cycleStep,Nat.add_comm] using same
  have anchors : ∃ a,a ∈ A ∧ cycleStep a d ∈ A := by
    apply Classical.byContradiction
    intro none
    have separate : (A++A.map (fun i => cycleStep i d)).Nodup := List.nodup_append.mpr
      ⟨nd,nd.map _ (fun _ _ different same => different (shiftInjective same)),by
        intro a ha b hb same
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
        exact none ⟨i,hi,same ▸ ha⟩⟩
    have cap := separate.length_le_of_subset
      (show A++A.map (fun i => cycleStep i d) ⊆ List.finRange c from fun _ _ => List.mem_finRange _)
    have size : A.length=G.neighbourCountOn cycle v := by
      simp only [A,Graph.neighbourCountOn_eq_countP,List.countP_eq_length_filter]
    simp only [List.length_append,List.length_map,List.length_finRange] at cap
    omega
  obtain ⟨a,ha,hb⟩ := anchors
  let P := G.path_along_cycle cycle injective rim a short
  let Q := P.snoc v (fun i => (outside (cycleStep a i.val)).symm) (G.symmetric (membership.mp hb))
  have actual : ContainsExact G (d+2) :=
    ⟨Q.vertex,Q.injective,G.cycle_embedding_of_closed_path Q (membership.mp ha)⟩
  have length : d+2=k := by dsimp only [d];omega
  rwa [length] at actual

#check cycles_from_majority_contacts
#print axioms cycles_from_majority_contacts
end Erdos556External.DenseCycleInsertion

