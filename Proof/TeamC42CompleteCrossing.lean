module
public meta import Lean.PrivateName
import all TeamC42Bipartite
import all EvenSeparatorDeficit
import all Erdos556External.Even47GraphCaps
import Mathlib.Tactic.FinCases

namespace Erdos556External.TeamC42CompleteCrossing

open RamseyC9 ExteriorBlockReduction
open scoped Classical BigOperators
set_option autoImplicit false

macro "c42BipFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamC42Bipartite name.getId))

private theorem cycle {n : Nat} (G : Graph n) (X Y : Finset (Fin n)) (a b x : Fin n)
    (xCount : X.card=20) (yCount : 21≤Y.card) (separate : Disjoint X Y)
    (aY : a∈Y) (bY : b∈Y) (different : a≠b)
    (freshX : x∉X) (freshY : x∉Y)
    (complete : ∀ u∈X,∀ v∈Y,G.Adj u v)
    (xa : G.Adj x a) (xb : G.Adj x b) : ContainsExact G 42 := by
  classical
  have pick (S : Finset (Fin n)) (y : Fin n) (hi : y∈S) (enough : 20≤S.card) :
      ∃ f : Fin 20 ↪ Fin n,f 0=y ∧ ∀ j,f j∈S :=
    (c42BipFact% Erdos556External.TeamC42Bipartite.rooted_subset) S y hi enough
  obtain ⟨first,firstX⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  obtain ⟨A,_,inX⟩ := pick X first firstX (by omega)
  have yErase := Finset.card_erase_add_one bY
  obtain ⟨B,firstB,inY⟩ := pick (Y.erase b) a (Finset.mem_erase.mpr ⟨different,aY⟩) (by omega)
  let L : Fin (20+20)→Fin n := Fin.addCases A B
  have labelA (i : Fin 20) : L (Fin.castAdd 20 i)=A i := Fin.addCases_left i
  have labelB (j : Fin 20) : L (Fin.natAdd 20 j)=B j := Fin.addCases_right j
  have injective : Function.Injective L := by
    intro i j eq
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · rw [labelA,labelA] at eq
      exact congrArg (Fin.castAdd 20) (A.injective eq)
    · rw [labelA,labelB] at eq
      exact (Finset.disjoint_left.mp separate (inX _) (eq.symm ▸ Finset.mem_of_mem_erase (inY _))).elim
    · rw [labelB,labelA] at eq
      exact (Finset.disjoint_left.mp separate (inX _) (eq ▸ Finset.mem_of_mem_erase (inY _))).elim
    rw [labelB,labelB] at eq
    exact congrArg (Fin.natAdd 20) (B.injective eq)
  have belongs (i : Fin (20+20)) : L i∈X ∨ L i∈Y.erase b := by
    induction i using Fin.addCases
    · rw [labelA]
      exact Or.inl (inX _)
    rw [labelB]
    exact Or.inr (inY _)
  let H := ((c42BipFact% Erdos556External.TeamC42Bipartite.boolean) G).induced L injective
  let l : Fin 20 ↪ Fin 40 := Fin.castAddEmb 20
  let r : Fin 20 ↪ Fin 40 := Fin.natAddEmb 20
  have outside : Disjoint (Set.range l) (Set.range r) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,rfl⟩ ⟨j,same⟩
    have impossible := congrArg Fin.val same
    change 20+j.val=i.val at impossible
    omega
  have covered : C13BrandtPrescribedBipartite.absent H l r=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro point bad
    have absent := (Finset.mem_filter.mp bad).2
    change decide (G.Adj (L (Fin.castAdd 20 point.1)) (L (Fin.natAdd 20 point.2)))=false at absent
    rw [labelA,labelB,decide_eq_true (complete _ (inX _) _ (Finset.mem_of_mem_erase (inY _)))] at absent
    contradiction
  obtain ⟨W⟩ := C13BrandtPrescribedBipartite.from_zero H l r outside (by rw [covered];decide)
  have firstAt : L (W.vertex 0)=A 0 := (congrArg L W.first).trans (labelA 0)
  have lastAt : L (W.vertex (Fin.last 39))=a := (congrArg L W.last).trans ((labelB 0).trans firstB)
  let P : G.SimplePath 39 (A 0) a :=
    ⟨L ∘ W.vertex,injective.comp W.injective,firstAt,lastAt,
      fun i=>of_decide_eq_true (W.consecutive i)⟩
  let U := Graph.SimplePath.one (G.symmetric xa)
  have awayB (i : Fin 2) : U.vertex i≠b := by
    fin_cases i
    · exact different
    intro h
    change x=b at h
    exact freshY (h.symm ▸ bY)
  let V := U.snoc b awayB xb
  have awayA (i : Fin 3) : V.vertex i≠A 0 := by
    fin_cases i
    · intro h
      change a=A 0 at h
      exact Finset.disjoint_left.mp separate (h.symm ▸ inX 0) aY
    · intro h
      change x=A 0 at h
      exact freshX (h.symm ▸ inX 0)
    intro h
    change b=A 0 at h
    exact Finset.disjoint_left.mp separate (h.symm ▸ inX 0) bY
  let Q := V.snoc (A 0) awayA (G.symmetric (complete _ (inX 0) b bY))
  apply G.cycle_of_two_paths P Q (by decide) (by decide)
  intro i j early before eq
  change L (W.vertex i)=Q.vertex j at eq
  have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases cases with atA|atX|atB
  · have label : Q.vertex j=a := by
      have same : j=0 := Fin.ext atA
      subst j
      rfl
    have fixed := P.injective (eq.trans (label.trans P.last.symm))
    have idx := congrArg Fin.val fixed
    change i.val=39 at idx
    omega
  · have label : Q.vertex j=x := by
      have same : j=1 := Fin.ext atX
      subst j
      rfl
    rcases belongs (W.vertex i) with first | second
    · exact freshX ((eq.trans label) ▸ first)
    exact freshY (Finset.mem_of_mem_erase ((eq.trans label) ▸ second))
  have label : Q.vertex j=b := by
    have same : j=2 := Fin.ext atB
    subst j
    rfl
  rcases belongs (W.vertex i) with first | second
  · exact Finset.disjoint_left.mp separate ((eq.trans label) ▸ first) bY
  exact (Finset.mem_erase.mp ((eq.trans label) ▸ second)).1 rfl

#print axioms cycle
theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (size : A.length=20) (enough : 21≤S.length)
    {capB rawCap goal : Nat}
    (right : G.edgeCountIn (S++B)≤capB) (raw : G.edgeCountIn B≤rawCap)
    (price : capB+Even47Numerics.pairs (A++S).length-Even47Numerics.pairs S.length-1≤goal)
    (sparse : Even47Numerics.pairs (A++S).length+rawCap+B.length≤goal)
    (avoid : ¬ContainsExact G 42) : G.edgeCountIn (A++S++B)≤goal := by
  classical
  by_contra! above
  have zero : EvenSeparatorDeficit.deficit G A S=0 := by
    by_contra! excessive
    have cap := EvenSeparatorDeficit.bound G A S B once noCross right
      (show 0 < EvenSeparatorDeficit.deficit G A S by omega)
    omega
  obtain ⟨onceSides,onceB,sideB⟩ := List.nodup_append.mp once
  obtain ⟨onceA,onceS,sideS⟩ := List.nodup_append.mp onceSides
  let X := A.toFinset
  let Y := S.toFinset
  have sizeX : X.card=20 := (List.toFinset_card_of_nodup onceA).trans size
  have countY : Y.card=S.length := List.toFinset_card_of_nodup onceS
  have separate : Disjoint X Y := Finset.disjoint_left.mpr (fun x hx hy=>
    sideS x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl)
  change (EdgeDeficitBudget.missing G).edgeCountIn A+
    (∑ v∈Y,(EvenSeparatorInsertion.missed G X v).card)=0 at zero
  have complete (u : Fin n) (hu : u∈X) (v : Fin n) (hv : v∈Y) : G.Adj u v := by
    by_contra missing
    have witness : u∈EvenSeparatorInsertion.missed G X v := Finset.mem_filter.mpr ⟨hu,fun adjacent=>
      missing (G.symmetric adjacent)⟩
    have positive : 0 < (EvenSeparatorInsertion.missed G X v).card := Finset.card_pos.mpr ⟨u,witness⟩
    have pay := Finset.single_le_sum (f:=fun w=>(EvenSeparatorInsertion.missed G X w).card)
      (fun _ _=>Nat.zero_le _) hv
    omega
  have sparseRow (x : Fin n) (hx : x∈B) : G.degreeIn S x≤1 := by
    have few : (Y.filter (G.Adj x)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨aY,xa⟩ := Finset.mem_filter.mp ha
      obtain ⟨bY,xb⟩ := Finset.mem_filter.mp hb
      by_contra different
      have freshX : x∉X := fun h=>sideB x (List.mem_append_left _ (List.mem_toFinset.mp h)) x hx rfl
      have freshY : x∉Y := fun h=>sideB x (List.mem_append_right _ (List.mem_toFinset.mp h)) x hx rfl
      exact avoid (cycle G X Y a b x sizeX (by omega) separate aY bY different freshX freshY complete xa xb)
    have eq : G.degreeIn S x=(Y.filter (G.Adj x)).card := by
      unfold Graph.degreeIn
      rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (onceS.filter _),List.toFinset_filter]
      simp only [decide_eq_true_eq]
      rfl
    exact eq.trans_le few
  have payB := CutEdgeBudget.row_sum_le B (G.degreeIn S) 1 sparseRow
  have partition := G.edgeCountIn_append (A++S) B
  rw [CutEdgeBudget.cross_symmetric] at partition
  have sameSum : (B.map (G.degreeIn (A++S))).sum=(B.map (G.degreeIn S)).sum := by
    congr 1
    apply List.map_congr_left
    intro x onB
    have noA : ∀ y∈A,¬G.Adj x y := fun y hy hit=>noCross y hy x onB (G.symmetric hit)
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G A x noA,Nat.zero_add]
  rw [sameSum] at partition
  have allPairs : G.edgeCountIn (A++S)≤Even47Numerics.pairs (A++S).length := by
    have count := EdgeDeficitBudget.edges_partition G (A++S) onceSides
    rw [Even47GraphCaps.pairs_eq_choose]
    omega
  omega

#print axioms bound

end Erdos556External.TeamC42CompleteCrossing
