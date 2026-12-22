module
import all C66HamiltonianShore
import all C66ShortShore
import all C68CutContacts

/-! Private Erdős #556 collaboration under Christian Hissibini.
The lone crossing witness for order 132 gives an exact 66-cycle
on the original vertices of its two shores and separator. -/
namespace Erdos556External.C66ActualCrossing

open RamseyC9 Finset
open scoped Classical BigOperators
set_option autoImplicit false

private theorem snoc_inside {n d : Nat} {G : Graph n} {a b c : Fin n}
    (P : G.SimplePath d a b) (fresh : ∀ i, P.vertex i ≠ c) (link : G.Adj b c)
    (C : Finset (Fin n)) (pathOn : ∀ i, P.vertex i ∈ C) (nextOn : c ∈ C) :
    ∀ i, (P.snoc c fresh link).vertex i ∈ C := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Graph.SimplePath.snoc,Fin.lastCases_last] using nextOn
  | cast i => simpa only [Graph.SimplePath.snoc,Fin.lastCases_castSucc] using pathOn i

theorem exact {n : Nat} (G : Graph n) (A S B : Finset (Fin n))
    (sizeA : A.card=54) (sizeS : S.card=17)
    (sizeB : B.card=61)
    (apartAS : Disjoint A S) (apartAB : Disjoint A B) (apartSB : Disjoint S B)
    (minimumA : ∀ x∈A,25≤G.degreeIn A.toList x)
    (minimumB : ∀ x∈B,25≤G.degreeIn B.toList x)
    (budgetA : (EdgeDeficitBudget.missing G).edgeCountIn A.toList≤252)
    (budgetB : (EdgeDeficitBudget.missing G).edgeCountIn B.toList+
      ∑ v∈S,(B.filter (fun b => ¬G.Adj v b)).card ≤700)
    (touchesA : ∀ s∈S,∃ a∈A,G.Adj s a)
    (touchesB : ∀ s∈S,∃ b∈B,G.Adj s b)
    (spreadA : ∀ a∈A,∃ s∈S,∃ b∈A,b≠a ∧ G.Adj s b) :
    ExteriorBlockReduction.ContainsExact G 66 := by
  classical
  let m (s : Fin n) := (B.filter (fun b => ¬G.Adj s b)).card
  obtain ⟨s,onS,best⟩ := S.exists_min_image m (card_pos.mp (by omega))
  obtain ⟨t,onS',differentS,x,onA,y,onA',differentA,sx,ty⟩ :=
    C68CutContacts.distinct_ends G A S onS (by omega) touchesA spreadA
  obtain ⟨a,onB,ta⟩ := touchesB t onS'
  have paid : 17*m s ≤ ∑ z∈S,m z := by
    have count := Finset.sum_le_sum (fun z hz => best z hz)
    rwa [Finset.sum_const_nat (fun _ _ => rfl),sizeS] at count
  have budgetBest : (EdgeDeficitBudget.missing G).edgeCountIn B.toList+17*m s≤700 := by
    change _+(∑ v∈S,m v)≤700 at budgetB
    omega
  have contact : 61 ≤ (B.filter (G.Adj s)).card + m s := by
    have partition := Finset.card_filter_add_card_filter_not (s:=B) (G.Adj s)
    rw [←sizeB]
    exact le_of_eq partition.symm
  obtain ⟨P,leftOn⟩ :=
    C66HamiltonianShore.path_fiftythree G A sizeA minimumA budgetA x y onA onA' differentA
  obtain ⟨b,Q,rightOn,sb⟩ :=
    C66ShortShore.path_nine G B minimumB a s onB contact budgetBest
  have freshT (i : Fin 10) : Q.reverse.vertex i ≠ t :=
    fun eq => disjoint_left.mp apartSB onS' (eq ▸ rightOn i.rev)
  let R := Q.reverse.snoc t freshT (G.symmetric ta)
  have ROn : ∀ i, R.vertex i ∈ B ∪ {t} :=
    snoc_inside Q.reverse freshT (G.symmetric ta) (B ∪ {t})
      (fun i => mem_union_left _ (rightOn i.rev)) (mem_union_right _ (mem_singleton.mpr rfl))
  have freshY (i : Fin 11) : R.vertex i ≠ y := by
    intro eq
    have side : y∈B ∪ {t} := eq ▸ ROn i
    rcases mem_union.mp side with old | assigned
    · exact disjoint_left.mp apartAB onA' old
    exact disjoint_left.mp apartAS onA' ((mem_singleton.mp assigned).symm ▸ onS')
  let W := (R.snoc y freshY ty).reverse
  have WOn (i : Fin 12) : W.vertex i ∈ insert y (B ∪ {t}) := by
    apply snoc_inside R freshY ty (insert y (B ∪ {t}))
    · exact fun j => mem_insert_of_mem (ROn j)
    · exact mem_insert_self _ _
  have freshS (i : Fin 12) : W.vertex i ≠ s := by
    intro eq
    have side : s∈insert y (B ∪ {t}) := eq ▸ WOn i
    rcases mem_insert.mp side with same | rest
    · exact disjoint_left.mp apartAS onA' (same ▸ onS)
    rcases mem_union.mp rest with inner | named
    · exact disjoint_left.mp apartSB onS inner
    exact differentS (mem_singleton.mp named).symm
  let U := W.snoc s freshS (G.symmetric sb)
  have UOn : ∀ i, U.vertex i ∈ insert y (B ∪ S) := by
    apply snoc_inside W freshS (G.symmetric sb)
    · intro i
      rcases mem_insert.mp (WOn i) with named | rest
      · exact mem_insert.mpr (.inl named)
      apply mem_insert_of_mem
      rcases mem_union.mp rest with inner | named
      · exact mem_union_left _ inner
      · exact mem_union_right _ ((mem_singleton.mp named).symm ▸ onS')
    · exact mem_insert_of_mem (mem_union_right _ onS)
  have freshX (i : Fin 13) : U.vertex i ≠ x := by
    intro eq
    have side : x∈insert y (B ∪ S) := eq ▸ UOn i
    rcases mem_insert.mp side with named | rest
    · exact differentA named
    rcases mem_union.mp rest with inner | separator
    · exact disjoint_left.mp apartAB onA inner
    exact disjoint_left.mp apartAS onA separator
  let T := U.snoc x freshX sx
  have nonEnd (i : Fin 54) (early : i.val < 53) : P.vertex i ≠ y := by
    intro eq
    have index := P.injective (eq.trans P.last.symm)
    have fixed := congrArg Fin.val index
    change i.val=53 at fixed
    omega
  have apart (i : Fin 54) (j : Fin 14) (ei : i.val<53) (ej : j.val<13) :
      P.vertex i ≠ T.vertex j := by
    induction j using Fin.lastCases with
    | last => change 13<13 at ej; omega
    | cast j =>
      simp only [T,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      intro eq
      have side : P.vertex i∈insert y (B ∪ S) := eq.symm ▸ UOn j
      rcases mem_insert.mp side with named | rest
      · exact nonEnd i ei named
      rcases mem_union.mp rest with inner | separator
      · exact disjoint_left.mp apartAB (leftOn i) inner
      exact disjoint_left.mp apartAS (leftOn i) separator
  exact G.cycle_of_two_paths P T (by decide) (by decide) apart

#print axioms exact

end Erdos556External.C66ActualCrossing
