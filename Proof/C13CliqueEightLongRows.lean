module
import all C13CliqueEightLongGeometry
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. The three types of rows on a
shortest long return at a nine-clique. -/
namespace Erdos556External.C13CliqueEightLongRows

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueEightLongGeometry
open C13CliqueTenRowLedger
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 8 ↪ Fin n}

def labels (M : Shortest G f 4) : Fin (M.length+1) ↪ Fin n :=
  ⟨M.route.path.vertex,M.route.path.injective⟩

noncomputable def pathSet (M : Shortest G f 4) : Finset (Fin n) := Finset.univ.map (labels M)

theorem in_path (M : Shortest G f 4) (x : Fin n) :
    x∈pathSet M ↔ x∈Set.range M.route.path.vertex := by simp [pathSet,labels,Set.mem_range]

private def edgeAllowed (p : Nat) (i j : Fin (p+1)) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i.val+2 ≤ j.val ∧ p ≤ j.val-i.val+2) ∨ (j.val+2 ≤ i.val ∧ p ≤ i.val-j.val+2)

private instance (p : Nat) (i j : Fin (p+1)) : Decidable (edgeAllowed p i j) :=
  by unfold edgeAllowed; infer_instance

private theorem path_allowed (M : Shortest G f 4) (i j : Fin (M.length+1))
    (e : G.adj (labels M i) (labels M j)=true) : edgeAllowed M.length i j := by
  have upper (a b : Fin (M.length+1)) (order : a.val < b.val)
      (edge : G.adj (labels M a) (labels M b)=true) :
      a.val+1=b.val ∨ (a.val+2 ≤ b.val ∧ M.length ≤ b.val-a.val+2) := by
    by_cases consecutive : a.val+1=b.val
    · exact Or.inl consecutive
    right
    have top := b.isLt
    refine ⟨by omega,?_⟩
    by_contra! below
    exact chord M a b (by omega) (by omega) edge
  unfold edgeAllowed
  by_cases earlier : i.val < j.val
  · rcases upper i j earlier e with h|h
    · exact Or.inl h
    exact Or.inr (Or.inr (Or.inl h))
  have later : j.val < i.val := by
    by_contra! no
    have eq : i=j := Fin.ext (by omega)
    simp [eq,G.loopless] at e
  rcases upper j i later ((G.symm _ _).trans e) with h|h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr (Or.inr h))

private theorem path_arithmetic : ∀ p : Fin 50,11 ≤ p.val →
    (∑ i : Fin (p.val+1),((Finset.univ : Finset (Fin (p.val+1))).filter (edgeAllowed p.val i)).card)
      ≤2*(p.val+6) := by decide +kernel

theorem path_edges (M : Shortest G f 4) (lo : 11 ≤ M.length) (hi : M.length ≤ 49) :
    G.edgeCountIn (pathSet M).toList ≤ M.length+6 := by
  classical
  let P := pathSet M
  let e := labels M
  have compare (i : Fin (M.length+1)) : (row G P (e i)).card≤
      ((Finset.univ : Finset (Fin (M.length+1))).filter (edgeAllowed M.length i)).card := by
    change (row G (Finset.univ.map e) (e i)).card≤_
    rw [by_image]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,path_allowed M _ _ (Finset.mem_filter.mp hj).2⟩
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (M.length+1)))) (fun i _=>compare i)
  have fromPaths := C13PartitionEdgeLedger.diagonal G P
  rw [directed_rows] at fromPaths
  change (∑ x∈Finset.univ.map e,(row G P x).card)=_ at fromPaths
  rw [Finset.sum_map] at fromPaths
  have numeric := path_arithmetic ⟨M.length,by omega⟩ lo
  change (∑ i : Fin (M.length+1),
    ((Finset.univ : Finset (Fin (M.length+1))).filter (edgeAllowed M.length i)).card)
      ≤ 2*(M.length+6) at numeric
  change G.edgeCountIn P.toList ≤ M.length+6
  omega

#print axioms path_edges
end Erdos556External.C13CliqueEightLongRows
