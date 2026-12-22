module
import all Odd70ClosurePaths

/-! Christian Hissibini, private. The maximum complement degree and the
size of its non-isolated set are correlated. This closes the balanced
two-component cuts at the head for m=67,68,69. -/
namespace Erdos556External.Odd67ClosurePaths

open SimpleGraph
open SeparatorGeometry (ComponentPath)
open HamiltonConnectedOre Erdos556.OddWindows
open scoped Classical BigOperators
set_option autoImplicit false

def verify (n minimum missing : Nat) : Bool :=
  let lo := (n-1)/2
  let hi := n-1-minimum
  (List.range (hi+1-lo)).all fun i =>
    let peak := lo+i
    decide (2*missing<(peak+1)*(n-2-peak))

theorem weaken {n minimum a b : Nat} (le : a≤b) (checked : verify n minimum b=true) :
    verify n minimum a=true := by
  unfold verify at checked ⊢
  apply List.all_eq_true.mpr
  intro i member
  have fit := of_decide_eq_true (List.all_eq_true.mp checked i member)
  exact decide_eq_true (lt_of_le_of_lt (Nat.mul_le_mul_left 2 le) fit)

theorem spanning {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (size : 2≤Fintype.card V) (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (deficit : verify (Fintype.card V) δ Gᶜ.edgeSet.ncard=true)
    (x y : V) (different : x≠y) : Nonempty (ComponentPath G (Fintype.card V-1) x y) := by
  classical
  let n := Fintype.card V
  have sourceDegree (v : V) : δ≤G.degree v := (minimum v).trans_eq (Odd70ClosurePaths.physical_degree G v)
  have chooseEdge (H : SimpleGraph V) (contains : G≤H)
      (absent : ¬∀ u v : V,u≠v → H.Adj u v) :
      ∃ u v : V,u≠v ∧ ¬H.Adj u v ∧ n+1≤H.degree u+H.degree v := by
    by_contra! stopped
    have edgePair {u v : V} (edge : Hᶜ.Adj u v) : n-2≤Hᶜ.degree u+Hᶜ.degree v := by
      have one := H.degree_lt_card_verts u
      have two := H.degree_lt_card_verts v
      have pair := stopped u v edge.1 edge.2
      rw [H.degree_compl,H.degree_compl]
      omega
    let degreeSet := (Finset.univ : Finset V).image (fun v=>Hᶜ.degree v)
    have inhabited : degreeSet.Nonempty := ⟨Hᶜ.degree x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
    obtain ⟨z,_,atPeak⟩ := Finset.mem_image.mp (degreeSet.max'_mem inhabited)
    let peak := Hᶜ.degree z
    have peakBound (u : V) : Hᶜ.degree u≤peak := by
      rw [show peak=degreeSet.max' inhabited from atPeak]
      exact degreeSet.le_max' _ (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
    have hi : peak≤n-1-δ := by
      unfold peak
      rw [H.degree_compl]
      exact Nat.sub_le_sub_left ((sourceDegree z).trans (G.degree_le_of_le contains)) _
    have missingEdge : ∃ u v : V, Hᶜ.Adj u v := by
      by_contra! no
      exact absent (fun u v ne=>Classical.byContradiction fun miss=>no u v ⟨ne,miss⟩)
    obtain ⟨u,v,edge⟩ := missingEdge
    have pos : 0<peak := by
      have stock : 0<Hᶜ.degree u := (Hᶜ.degree_pos_iff_exists_adj u).mpr ⟨v,edge⟩
      exact stock.trans_le (peakBound u)
    have lo : (n-1)/2≤peak := by
      have bound := edgePair edge
      have left := peakBound u
      have right := peakBound v
      omega
    let A := insert z (Hᶜ.neighborFinset z)
    have aCard : A.card=peak+1 := by
      unfold A peak
      rw [Finset.card_insert_of_notMem (by simp),Hᶜ.card_neighborFinset_eq_degree]
    have weight (a : V) (member : a∈A) : n-2-peak≤Hᶜ.degree a := by
      rcases Finset.mem_insert.mp member with rfl | other
      · change n-2-peak≤peak
        omega
      have bound := edgePair ((Hᶜ.mem_neighborFinset z a).mp other)
      change n-2≤peak+Hᶜ.degree a at bound
      omega
    have counted : (peak+1)*(n-2-peak)≤2*Hᶜ.edgeFinset.card := by
      have selected : (∑ _a ∈ A,(n-2-peak))≤∑ a ∈ A,Hᶜ.degree a := Finset.sum_le_sum weight
      simp only [Finset.sum_const,Nat.nsmul_eq_mul,aCard] at selected
      exact selected.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)).trans
        Hᶜ.sum_degrees_eq_twice_card_edges.le)
    have enlarged : Hᶜ≤Gᶜ := fun _ _ edge=>⟨edge.1,fun e=>edge.2 (contains e)⟩
    have capped : Hᶜ.edgeFinset.card≤Gᶜ.edgeSet.ncard := by
      rw [←coe_edgeFinset,Set.ncard_coe_finset]
      exact Finset.card_le_card (SimpleGraph.edgeFinset_mono enlarged)
    have index : peak-(n-1)/2 ∈ List.range (n-1-δ+1-(n-1)/2) := List.mem_range.mpr (by omega)
    have row := List.all_eq_true.mp deficit _ index
    have budget := of_decide_eq_true row
    change 2*Gᶜ.edgeSet.ncard<((n-1)/2+(peak-(n-1)/2)+1)*
      (n-2-((n-1)/2+(peak-(n-1)/2))) at budget
    rw [show (n-1)/2+(peak-(n-1)/2)=peak by omega] at budget
    exact (not_le_of_gt budget) (counted.trans (Nat.mul_le_mul_left 2 capped))
  obtain ⟨H⟩ := HamiltonConnectedClosure.prescribed G size x y different chooseEdge
  let cast : Fin (Fintype.card V-1+1) → Fin (Fintype.card V) := Fin.cast (by omega)
  let P : Path G.Adj (Fintype.card V-1+1) :=
    ⟨H.vertex∘cast,H.vertex.injective.comp (Fin.cast_injective _),fun i=>H.edge i.val (by have := i.isLt;omega)⟩
  exact ⟨⟨P,H.starts,H.ends⟩⟩

#check spanning
#print axioms spanning
end Erdos556External.Odd67ClosurePaths
