module
import all C7HamiltonianSmallTables

/-! Relabel actual Hamiltonian graphs by their rim and, at even orders,
rotate to an edge within one parity class. -/
namespace Erdos556External.C7HamiltonianSmall

open RamseyC9 ExteriorBlockReduction C7HamiltonianSmallTables
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem edges_preserved {n : Nat} (G : Graph n) (f : Fin n → Fin n)
    (inj : Function.Injective f) : (G.induced f).edgeCount=G.edgeCount := by
  have onto := Finite.surjective_of_injective inj
  have same : ((List.finRange n).map f).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map inj) (List.nodup_finRange n)).mpr
    intro x
    constructor
    · intro _
      exact List.mem_finRange x
    · intro _
      obtain ⟨y,rfl⟩ := onto x
      exact List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩
  rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,G.edgeCountIn_perm same,Graph.edgeCountIn_finRange]

private def Wiring (n : Nat) (L : List (Fin n)) : Prop :=
  ∀ x y : Fin n,x≠y→x.val%2=y.val%2→∃ a : Fin n,∃ d∈L,
    (x=a ∧ y=cycleStep a d.val) ∨ (y=a ∧ x=cycleStep a d.val)

private instance (n : Nat) (L : List (Fin n)) : Decidable (Wiring n L) := by
  unfold Wiring
  infer_instance

private def Rotation (n : Nat) [NeZero n] : Prop :=
  (∀ a : Fin n,cycleStep a 0=a) ∧
  ∀ a : Fin n,Function.Injective (fun i : Fin n=>cycleStep a i.val) ∧
  ∀ i : Fin n,cycleStep a (cycleStep i 1).val=cycleStep (cycleStep a i.val) 1

private instance (n : Nat) [NeZero n] : Decidable (Rotation n) := by
  unfold Rotation Function.Injective
  infer_instance

private theorem even_cap {n : Nat} [NeZero n] (G : Graph n) (L : List (Fin n))
    (wiring : Wiring n L) (rotate : Rotation n)
    (ham : ∀ i,G.Adj i (cycleStep i 1)) (odd : ¬G.Bipartite) (absent : ¬ContainsExact G 7)
    (cap : Nat)
    (anchored : ∀ H : Graph n,(∀ i,H.Adj i (cycleStep i 1))→¬ContainsExact H 7→
      ∀ d∈L,H.Adj 0 d→H.edgeCount≤cap) : G.edgeCount≤cap := by
  classical
  have pair : ∃ x y,G.Adj x y ∧ x.val%2=y.val%2 := by
    by_contra! blocked
    refine odd ⟨fun x=>decide (x.val%2=0),?_⟩
    intro x y edge same
    have ne := blocked x y edge
    by_cases first : x.val%2=0
    · have last : y.val%2=0 := of_decide_eq_true (same.symm.trans (decide_eq_true first))
      exact ne (first.trans last.symm)
    have last : y.val%2≠0 := by
      intro zero
      exact first (of_decide_eq_true (same.trans (decide_eq_true zero)))
    exact ne (by omega)
  obtain ⟨x,y,edge,same⟩ := pair
  have different : x≠y := fun eq=>G.loopless y (eq ▸ edge)
  obtain ⟨a,d,hd,dir|dir⟩ := wiring x y different same
  all_goals
    have color : G.Adj a (cycleStep a d.val) := by
      rw [←dir.2,←dir.1]
      first | exact edge | exact G.symmetric edge
    let f (i : Fin n) := cycleStep a i.val
    have once : Function.Injective f := (rotate.2 a).1
    let H := G.induced f
    have bound : H.edgeCount≤cap := by
      apply anchored H
      · intro i
        change G.Adj (f i) (f (cycleStep i 1))
        rw [show f (cycleStep i 1)=cycleStep (f i) 1 from (rotate.2 a).2 i]
        exact ham (f i)
      · intro found
        exact absent (exact_cycle_of_induced G f once found)
      · exact hd
      · change G.Adj (cycleStep a 0) (cycleStep a d.val)
        rw [rotate.1]
        exact color
    exact (edges_preserved G f once) ▸ bound

theorem near_quarter {n : Nat} (G : Graph n) (low : 7≤n) (high : n≤12)
    (odd : ¬G.Bipartite) (dense : (n-1)*(n-1)+4<4*G.edgeCount)
    (cycle : ContainsExact G n) : ContainsExact G 7 := by
  by_contra absent
  obtain ⟨f,inj,ham⟩ := cycle
  let H := G.induced f
  have hHam : ∀ i,H.Adj i (cycleStep i 1) := ham
  have hAbsent : ¬ContainsExact H 7 := fun h=>absent (exact_cycle_of_induced G f inj h)
  have hOdd : ¬H.Bipartite := by
    intro color
    obtain ⟨p,proper⟩ := color
    let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    apply odd ⟨p∘e.symm,?_⟩
    intro x y edges
    change p (e.symm x)≠p (e.symm y)
    apply proper
    change G.Adj (e (e.symm x)) (e (e.symm y))
    simp [edges]
  have count : H.edgeCount=G.edgeCount := edges_preserved G f inj
  have domain : n=7∨n=8∨n=9∨n=10∨n=11∨n=12 := by omega
  rcases domain with rfl|rfl|rfl|rfl|rfl|rfl
  · exact absent ⟨f,inj,ham⟩
  · have limit := even_cap H [2,4] (by decide +kernel) (by decide +kernel) hHam hOdd hAbsent 13 (by
      intro J Jham Jnone d hd edge
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      rcases hd with rfl|rfl
      · exact (Jnone (order8_chord2_cycle J Jham edge)).elim
      exact order8_chord4_cap J Jham Jnone edge)
    omega
  · have limit := order9_cap H hHam hAbsent
    omega
  · have limit := even_cap H [2,4] (by decide +kernel) (by decide +kernel) hHam hOdd hAbsent 17 (by
      intro J Jham Jnone d hd edge
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      rcases hd with rfl|rfl
      · exact order10_chord2_cap J Jham Jnone edge
      exact (Jnone (order10_chord4_cycle J Jham edge)).elim)
    omega
  · have limit := order11_cap H hHam hAbsent
    omega
  have limit := even_cap H [2,4,6] (by decide +kernel) (by decide +kernel) hHam hOdd hAbsent 30 (by
    intro J Jham Jnone d hd edge
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact order12_chord2_cap J Jham Jnone edge
    · exact (order12_chord4_cap J Jham Jnone edge).trans (by decide)
    exact (Jnone (order12_chord6_cycle J Jham edge)).elim)
  omega

#print axioms near_quarter
end Erdos556External.C7HamiltonianSmall
