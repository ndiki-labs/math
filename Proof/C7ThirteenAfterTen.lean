module
import all C7TenRimBipartition
import all C7ThirteenFrontier

/-! The order-thirteen extremal inequality reduces to a spanning
two-connected block with circumference exactly eight. -/
namespace Erdos556External.C7ThirteenAfterTen

open RamseyC9 ExteriorBlockReduction C7ThirteenTenExterior C7HamiltonianSmallTables
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem transfer_two {n m : Nat} {G : Graph n} {H : Graph m} (e : Fin n≃Fin m)
    (edges : ∀ i j,H.Adj (e i) (e j) ↔ G.Adj i j) (two : G.IsTwoConnected) :
    H.IsTwoConnected := by
  have eq : n=m := by simpa using Fintype.card_congr e
  refine ⟨eq ▸ two.1,?_⟩
  intro r u v ur vr
  have eUR : e.symm u≠e.symm r := fun h=>ur (e.symm.injective h)
  have eVR : e.symm v≠e.symm r := fun h=>vr (e.symm.injective h)
  obtain ⟨k,P,away⟩ := two.2 (e.symm r) (e.symm u) (e.symm v) eUR eVR
  let Q : H.SimplePath k u v :=
    ⟨e∘P.vertex,e.injective.comp P.injective,by simpa using congrArg e P.first,
      by simpa using congrArg e P.last,fun i=>(edges _ _).mpr (P.consecutive i)⟩
  exact ⟨k,Q,fun i eq=>away i (e.injective (eq.trans (e.apply_symm_apply r).symm))⟩

private theorem labelled_ten (G : Graph 13) (ham : ∀ i,(clip G).Adj i (cycleStep i 1))
    (two : G.IsTwoConnected) (odd : ¬G.Bipartite) (avoid : ¬ContainsExact G 7)
    (long : ¬G.HasCycleAtLeast 11) (dense : 34≤G.edgeCount) : False := by
  have floor := core_floor G ham long dense
  have bip : (clip G).Bipartite := by
    by_contra mixed
    have noCore : ¬ContainsExact (clip G) 7 := fun cycle=>
      avoid (exact_cycle_of_induced G inside (Fin.castLEEmb (by decide : 10≤13)).injective cycle)
    have cap := (smallRimFact% Erdos556External.C7HamiltonianSmall.even_cap)
      (clip G) [2,4] (by decide +kernel) (by decide +kernel) ham mixed noCore 17 (by
        intro J Jham Jnone d hd edge
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
        rcases hd with rfl|rfl
        · exact order10_chord2_cap J Jham Jnone edge
        exact (Jnone (order10_chord4_cycle J Jham edge)).elim)
    omega
  exact odd (C7TenRimBipartition.extend_bipartition G two (C7TenRimPorts.parity_cut bip ham)
    ham long dense avoid)

private theorem with_ten (G : Graph 13) (ten : ContainsExact G 10)
    (two : G.IsTwoConnected) (odd : ¬G.Bipartite) (avoid : ¬ContainsExact G 7)
    (long : ¬G.HasCycleAtLeast 11) (dense : 34≤G.edgeCount) : False := by
  classical
  obtain ⟨f,one,edges⟩ := ten
  let A := Finset.univ.map (⟨f,one⟩ : Fin 10 ↪ Fin 13)
  let B := Finset.univ \ A
  have bCount : B.card=3 := by
    change (Finset.univ \ A).card=3
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [A]
  let p := (Finset.equivFinOfCardEq bCount).symm
  let label (i : Fin 13) := if h : i.val<10 then f ⟨i.val,h⟩ else
    (p ⟨i.val-10,by have := i.isLt;omega⟩).val
  have on_rim (i : Fin 10) : label (inside i)=f i := by
    change (if h : i.val<10 then f ⟨i.val,h⟩ else _)=f i
    rw [dite_eq_left i.isLt]
  have inj : Function.Injective label := by
    intro i j eq
    unfold label at eq
    split at eq <;> split at eq
    · exact Fin.ext (show i.val=j.val from congrArg (fun z : Fin 10=>z.val) (one eq))
    · rename_i hi hj
      let z : Fin 3 := ⟨j.val-10,by have := j.isLt;omega⟩
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp (p z).property).2
      exact (notA (Finset.mem_map.mpr ⟨⟨i.val,hi⟩,Finset.mem_univ _,eq⟩)).elim
    · rename_i hi hj
      let z : Fin 3 := ⟨i.val-10,by have := i.isLt;omega⟩
      have notA : (p z).val∉A := (Finset.mem_sdiff.mp (p z).property).2
      exact (notA (Finset.mem_map.mpr ⟨⟨j.val,hj⟩,Finset.mem_univ _,eq.symm⟩)).elim
    rename_i hi hj
    have same := congrArg Fin.val (p.injective (Subtype.ext eq))
    apply Fin.ext
    change i.val-10=j.val-10 at same
    omega
  let H := G.induced label
  let equiv := Equiv.ofBijective label ⟨inj,Finite.surjective_of_injective inj⟩
  have agrees (i j : Fin 13) : H.Adj (equiv.symm i) (equiv.symm j) ↔ G.Adj i j := by
    change G.Adj (equiv (equiv.symm i)) (equiv (equiv.symm j)) ↔ _
    simp
  have real (i : Fin 10) : (clip H).Adj i (cycleStep i 1) := by
    change G.Adj (label (inside i)) (label (inside (cycleStep i 1)))
    have edge := edges i
    rw [show Erdos556.next i=cycleStep i 1 from Fin.ext rfl] at edge
    simpa only [on_rim] using edge
  have hOdd : ¬H.Bipartite := by
    rintro ⟨q,hq⟩
    exact odd ⟨q∘equiv.symm,fun i j e=>hq _ _ ((agrees i j).mpr e)⟩
  have hLong : ¬H.HasCycleAtLeast 11 := by
    rintro ⟨k,atLeast,vertices,distinct,links⟩
    exact long ⟨k,atLeast,label∘vertices,inj.comp distinct,links⟩
  have hDense : 34≤H.edgeCount :=
    ((smallRimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G label inj).symm ▸ dense
  exact labelled_ten H real (transfer_two equiv.symm agrees two) hOdd
    (fun h=>avoid (exact_cycle_of_induced G label inj h)) hLong hDense

theorem only_eight {G : Graph 13} (odd : ¬G.Bipartite) (avoid : ¬ContainsExact G 7)
    (dense : 34≤G.edgeCount) : G.IsTwoConnected ∧ ¬G.HasCycleAtLeast 9 ∧ ContainsExact G 8 := by
  obtain ⟨noEleven,large,B,hOrder,hTwo⟩ := C7ThirteenFrontier.obstruction odd avoid dense
  have two : G.IsTwoConnected := by
    cases B with
    | mk k f inj =>
      change k=13 at hOrder
      subst k
      let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
      exact transfer_two e (fun _ _=>Iff.rfl) hTwo
  have noTen : ¬G.HasCycleAtLeast 10 := by
    rintro ⟨k,atLeast,f,inj,legs⟩
    by_cases extra : 11≤k
    · exact noEleven ⟨k,extra,f,inj,legs⟩
    have eq : k=10 := by omega
    subst k
    exact with_ten G ⟨f,inj,legs⟩ two odd avoid noEleven dense
  have noNine : ¬G.HasCycleAtLeast 9 := by
    rintro ⟨k,atLeast,f,inj,legs⟩
    by_cases extra : 10≤k
    · exact noTen ⟨k,extra,f,inj,legs⟩
    have eq : k=9 := by omega
    subst k
    have cap := C7ThirteenNineRim.with_nine G ⟨f,inj,legs⟩ avoid noTen
    omega
  obtain ⟨k,atLeast,f,inj,legs⟩ := large
  have eq : k=8 := by
    by_contra! neq
    exact noNine ⟨k,by omega,f,inj,legs⟩
  subst k
  exact ⟨two,noNine,f,inj,legs⟩

#print axioms only_eight
end Erdos556External.C7ThirteenAfterTen
