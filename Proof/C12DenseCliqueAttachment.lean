module
import all C12ExteriorGeodesic
import all RamseyC12.Cuts
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. An independent exterior would put
enough neighbours in the actual clique to make a twelve-cycle. -/
namespace Erdos556External.C12DenseCliqueAttachment

open RamseyC12 C12ExteriorGeodesic SimpleGraph
set_option autoImplicit false

theorem min_degree {n : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (lower : 36≤n) (x : Fin n) : step n+1≤((physicalGraph G).neighborSet x).ncard := by
  classical
  let U := (List.finRange n).toFinset.filter (fun y=>G.adj x y=true)
  have physical : (U : Set (Fin n))=(physicalGraph G).neighborSet x := by
    ext v
    simp [U,physicalGraph]
  rw [←physical,Set.ncard_coe_finset]
  have edges : U.card=G.degree x := by
    unfold Graph.degree Graph.degreeIn
    have count := (List.nodup_finRange n).card_eq_countP (P := fun y=>G.adj x y=true)
    have test : (fun b => decide (G.adj x b=true))=G.adj x := by
      funext b
      cases G.adj x b <;> rfl
    rw [test] at count
    exact count
  rw [edges]
  exact minimal_degree_floor G minimal (by omega) x

private theorem choose_distinct {α : Type} [DecidableEq α] (m : Nat)
    (rows : Fin m→Finset α) (width : ∀ i,m≤(rows i).card) :
    ∃ c : Fin m→α,Function.Injective c ∧ ∀ i,c i∈rows i := by
  induction m with
  | zero => exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ m ih =>
    let lift (i : Fin m) := i.castSucc
    obtain ⟨c,once,member⟩ := ih (rows ∘ lift) (fun i=>(Nat.le_succ m).trans (width (lift i)))
    let used := Finset.univ.image c
    have usedSmall : used.card≤m := Finset.card_image_le.trans (by simp)
    obtain ⟨x,last,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (usedSmall.trans_lt (width (Fin.last m)))
    let selected : Fin (m+1)→α := Fin.lastCases x c
    have avoid (i : Fin m) : c i≠x :=
      fun eq=>fresh (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
    refine ⟨selected,?_,?_⟩
    · intro i j eq
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · exact False.elim (avoid _ (by simpa [selected] using eq.symm))
      · exact False.elim (avoid _ (by simpa [selected] using eq))
      · exact congrArg Fin.castSucc (once (by simpa [selected] using eq))
    intro i
    induction i using Fin.lastCases
    · simpa [selected] using last
    simpa [selected,lift] using member _

private def layout : Fin 12→Fin 7 ⊕ Fin 5 :=
  ![.inl 0,.inr 0,.inl 1,.inr 1,.inl 2,.inr 2,.inl 3,.inr 3,.inl 4,.inr 4,.inl 5,.inl 6]

private theorem cycle_of_wide_rows {n r : Nat} (G : Graph n) (order : 7≤r)
    (f : Fin r→Fin n) (once : Function.Injective f)
    (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (v : Fin 5→Fin n) (different : Function.Injective v) (apart : ∀ i j,v i≠f j)
    (neighbor : Fin 5→Finset (Fin r))
    (wide : ∀ i,6≤(neighbor i).card)
    (widePair : ∀ i j,6≤(neighbor i∩neighbor j).card)
    (edge : ∀ i j,j∈neighbor i → G.adj (v i) (f j)=true) : ContainsC12 G := by
  classical
  let row : Fin 6→Finset (Fin r) :=
    ![neighbor 0,neighbor 0∩neighbor 1,neighbor 1∩neighbor 2,
      neighbor 2∩neighbor 3,neighbor 3∩neighbor 4,neighbor 4]
  have rowWidth (i : Fin 6) : 6≤(row i).card := by
    fin_cases i
    · exact wide 0
    · exact widePair 0 1
    · exact widePair 1 2
    · exact widePair 2 3
    · exact widePair 3 4
    · exact wide 4
  obtain ⟨c,selected,chosen⟩ := choose_distinct 6 row rowWidth
  let used := Finset.univ.image c
  have few : used.card≤6 := Finset.card_image_le.trans (by simp)
  obtain ⟨spare,_,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s:=used) (t:=Finset.univ) (few.trans_lt (by simp;omega))
  have spare_ne (i : Fin 6) : c i≠spare :=
    fun eq=>fresh (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
  let q : Fin 7→Fin r := Fin.lastCases spare c
  have qLast : q (Fin.last 6)=spare := Fin.lastCases_last
  have qCast (i : Fin 6) : q i.castSucc=c i := Fin.lastCases_castSucc i
  have qOnce : Function.Injective q := by
    intro i j eq
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · exact False.elim (spare_ne _ (by simpa only [qCast,qLast] using eq.symm))
    · exact False.elim (spare_ne _ (by simpa only [qCast,qLast] using eq))
    · exact congrArg Fin.castSucc (selected (by simpa [q] using eq))
  let merge : Fin 7 ⊕ Fin 5→Fin n := Sum.elim (f ∘ q) v
  have mergeOnce : Function.Injective merge := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg Sum.inl (qOnce (once eq))
    · exact False.elim (apart _ _ eq.symm)
    · exact False.elim (apart _ _ eq)
    · exact congrArg Sum.inr (different eq)
  have layoutOnce : ∀ a b : Fin 12,layout a=layout b → a=b := by decide +kernel
  have h0 : c 0∈neighbor 0 := chosen 0
  have h1 : c 1∈neighbor 0∩neighbor 1 := chosen 1
  have h2 : c 2∈neighbor 1∩neighbor 2 := chosen 2
  have h3 : c 3∈neighbor 2∩neighbor 3 := chosen 3
  have h4 : c 4∈neighbor 3∩neighbor 4 := chosen 4
  have h5 : c 5∈neighbor 4 := chosen 5
  have both {i : Fin 5} {a : Fin r} (h : a∈neighbor i) :
      G.adj (f a) (v i)=true := (G.symm _ _).trans (edge i a h)
  refine ⟨merge ∘ layout,mergeOnce.comp layoutOnce,?_⟩
  intro i j next
  have jValue : j=⟨(i.val+1)%12,Nat.mod_lt _ (by decide)⟩ := Fin.ext next
  subst j
  fin_cases i
  · exact both h0
  · exact edge 0 _ (Finset.mem_inter.mp h1).1
  · exact both (Finset.mem_inter.mp h1).2
  · exact edge 1 _ (Finset.mem_inter.mp h2).1
  · exact both (Finset.mem_inter.mp h2).2
  · exact edge 2 _ (Finset.mem_inter.mp h3).1
  · exact both (Finset.mem_inter.mp h3).2
  · exact edge 3 _ (Finset.mem_inter.mp h4).1
  · exact both (Finset.mem_inter.mp h4).2
  · exact edge 4 _ h5
  · exact clique _ _ (spare_ne 5)
  exact clique _ _ (spare_ne 0).symm

/-- When there is no exterior edge, the minimum degree and the small
reserved interior force a cycle through seven clique vertices and
five distinct exterior vertices. -/
theorem exterior_edge {n r : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (large : 36≤n) (upper : n≤45) (order : 7≤r)
    (f : Fin r→Fin n) (once : Function.Injective f)
    (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (avoid : ¬ContainsC12 G) (I : Set (Fin n))
    (size : I.ncard≤3) (capacity : I.ncard+r≤11) :
    ∃ x y : ↥((I∪Set.range f)ᶜ), ((physicalGraph G).induce (I∪Set.range f)ᶜ).Adj x y := by
  classical
  by_contra! absent
  let T := (I∪Set.range f)ᶜ
  have cardinal : 5≤Fintype.card T := by
    have total := Set.ncard_add_ncard_compl (I∪Set.range f)
    rw [Nat.card_eq_fintype_card,Fintype.card_fin] at total
    have union := Set.ncard_union_le I (Set.range f)
    rw [Set.ncard_range_of_injective once,Nat.card_eq_fintype_card,Fintype.card_fin] at union
    change (I∪Set.range f).ncard+Nat.card T=n at total
    rw [Nat.card_eq_fintype_card] at total
    omega
  let v : Fin 5↪T := (Fin.castLEEmb (by simpa using cardinal)).trans (Fintype.equivFin T).symm.toEmbedding
  let near (x : T) : Finset (Fin r) := Finset.univ.filter (fun j=>G.adj x.val (f j)=true)
  let lost : Finset (Fin n) := Finset.univ.filter (fun j=>j∈I)
  have loss : lost.card=I.ncard := by
    rw [←Set.ncard_coe_finset]
    congr 1
    ext j
    simp [lost]
  have degree_bound (x : T) : 10≤(near x).card+I.ncard := by
    let H := physicalGraph G
    let mapped := (near x).map ⟨f,once⟩
    have cover : H.neighborFinset x.val ⊆ mapped∪lost := by
      intro y hy
      have join := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      by_cases inside : y∈I
      · exact Finset.mem_union_right _ (by simpa [lost] using inside)
      by_cases inClique : y∈Set.range f
      · obtain ⟨j,rfl⟩ := inClique
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,join⟩,rfl⟩)
      exact False.elim (absent x ⟨y,fun h=>h.elim inside inClique⟩ join)
    have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    rw [Finset.card_map,loss] at bound
    rw [←Set.ncard_coe_finset,SimpleGraph.coe_neighborFinset] at bound
    have minimum := min_degree G minimal large x.val
    have nine : ∀ s : Fin 46,36≤s.val → 9≤step s.val := by decide +kernel
    have h : 9≤step n := nine ⟨n,by omega⟩ large
    exact (show 10≤step n+1 by omega).trans (minimum.trans bound)
  have wide (i : Fin 5) : 6≤(near (v i)).card := by
    have h := degree_bound (v i)
    omega
  have pair (i j : Fin 5) : 6≤(near (v i)∩near (v j)).card := by
    have u : (near (v i)∪near (v j)).card≤r := (Finset.card_le_univ _).trans (by simp)
    have sum := Finset.card_union_add_card_inter (near (v i)) (near (v j))
    have l := degree_bound (v i)
    have h := degree_bound (v j)
    omega
  apply avoid
  exact cycle_of_wide_rows G order f once clique (fun i=>(v i).val)
    (Subtype.val_injective.comp v.injective)
    (fun i j eq=>(v i).property (Or.inr ⟨j,eq.symm⟩))
    (fun i=>near (v i)) wide pair (fun i j hj=>(Finset.mem_filter.mp hj).2)

set_option pp.fullNames true in
#check @exterior_edge
#print axioms exterior_edge

end Erdos556External.C12DenseCliqueAttachment
