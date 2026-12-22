module
import all C13RimEars
import all C13RimTemplates
import all C13RimClosureStructure

/-! Christian Hissibini, private. A complete cut on the longest rim
forces the six-by-seven kernel in the actual graph. -/
namespace Erdos556External.C13BipartiteRim

open SimpleGraph C13RimGeometry C13RimClosureStructure C13StabilityRecruitment
open C13F0Transport (Kernel)
open scoped Classical
set_option autoImplicit false

structure Cut {V : Type} (G : SimpleGraph V) (R : Rim G) where
  label : Fin 12 ↪ V
  sameRange : Set.range label=Set.range R.vertex
  real : ∀ i j,C13RimTemplates.edge false i j=true → G.Adj (label i) (label j)

theorem lower_edges_retained (J H : SimpleGraph (Fin 12)) (incl : J≤H)
    (minimum : ∀ i,6≤J.degree i) (v : Fin 12) (low : H.degree v=6) :
    J.neighborFinset v=H.neighborFinset v := by
  classical
  have included : J.neighborFinset v⊆H.neighborFinset v := by
    intro u member
    exact (H.mem_neighborFinset v u).mpr (incl ((J.mem_neighborFinset v u).mp member))
  apply Finset.eq_of_subset_of_card_le included
  rw [J.card_neighborFinset_eq_degree,H.card_neighborFinset_eq_degree,low]
  exact minimum v

theorem cut_of_six {V : Type} {G : SimpleGraph V} (R : Rim G) (H : SimpleGraph (Fin 12))
    (minimum : ∀ i,6≤(G.comap R.vertex).degree i)
    (incl : G.comap R.vertex≤H)
    (closed : ∀ i j,i≠j → ¬H.Adj i j → H.degree i+H.degree j≤12)
    (six : (upper H).card=6) : Nonempty (Cut G R) := by
  classical
  let A := upper H
  let B := (Finset.univ : Finset (Fin 12)) \ A
  have aSize : Fintype.card ↥A=6 := by rw [Fintype.card_coe];exact six
  have bSize : Fintype.card ↥B=6 := by
    rw [Fintype.card_coe]
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    change A.card=6 at six
    omega
  let a : Fin 6 ≃ ↥A := (finCongr aSize).symm.trans (Fintype.equivFin ↥A).symm
  let b : Fin 6 ≃ ↥B := (finCongr bSize).symm.trans (Fintype.equivFin ↥B).symm
  let f : Fin 12 → Fin 12 := fun i=>Fin.addCases (m:=6) (n:=6) (Subtype.val ∘ a) (Subtype.val ∘ b) i
  have fInjective : Function.Injective f := by
    intro u v same
    induction u using (@Fin.addCases 6 6) with
    | left i =>
      induction v using (@Fin.addCases 6 6) with
      | left j =>
        exact congrArg (Fin.castAdd 6) (a.injective (Subtype.ext (by simpa only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using same)))
      | right j =>
        have sameSide : (a i).val=(b j).val := by simpa only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using same
        exact ((Finset.mem_sdiff.mp (b j).property).2 (sameSide ▸ (a i).property)).elim
    | right i =>
      induction v using (@Fin.addCases 6 6) with
      | left j =>
        have sameSide : (b i).val=(a j).val := by simpa only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using same
        exact ((Finset.mem_sdiff.mp (b i).property).2 (sameSide.symm ▸ (a j).property)).elim
      | right j =>
        exact congrArg (Fin.natAdd 6) (b.injective (Subtype.ext (by simpa only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using same)))
  let g : Fin 12 ↪ V := ⟨R.vertex ∘ f,R.vertex.injective.comp fInjective⟩
  have surj : Function.Surjective f := Finite.surjective_of_injective fInjective
  have ranges : Set.range g=Set.range R.vertex := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨f i,rfl⟩
    rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := surj i
    exact ⟨j,rfl⟩
  have hMin (v : Fin 12) : 6≤H.degree v := (minimum v).trans
    ((G.comap R.vertex).degree_le_of_le incl)
  have crosses (i j : Fin 6) : (G.comap R.vertex).Adj (a i).val (b j).val := by
    have low : (b j).val∉upper H := (Finset.mem_sdiff.mp (b j).property).2
    have degree := lower_degree H hMin _ low
    have ne : (a i).val≠(b j).val := fun equal=>low (equal ▸ (a i).property)
    have adjacent := upper_universal H hMin closed _ (a i).property _ ne
    have member := (H.mem_neighborFinset _ _).mpr adjacent.symm
    rw [←lower_edges_retained _ _ incl minimum _ degree] at member
    exact ((G.comap R.vertex).mem_neighborFinset _ _).mp member |>.symm
  refine ⟨⟨g,ranges,?_⟩⟩
  intro i j edge
  induction i using (@Fin.addCases 6 6) with
  | left u =>
    induction j using (@Fin.addCases 6 6) with
    | left v =>
      simp [C13RimTemplates.edge,show u.val<6 from u.isLt,show v.val<6 from v.isLt] at edge
    | right v =>
      have actual : G.Adj (R.vertex (a u).val) (R.vertex (b v).val) := crosses u v
      simpa only [g,f,Function.Embedding.coeFn_mk,Function.comp_apply,Fin.addCases_left,Fin.addCases_right] using actual
  | right u =>
    induction j using (@Fin.addCases 6 6) with
    | left v =>
      have actual : G.Adj (R.vertex (b u).val) (R.vertex (a v).val) := (crosses v u).symm
      simpa only [g,f,Function.Embedding.coeFn_mk,Function.comp_apply,Fin.addCases_left,Fin.addCases_right] using actual
    | right v =>
      simp [C13RimTemplates.edge] at edge

private theorem complete_kernel {V : Type} {G : SimpleGraph V}
    (A : Fin 6 ↪ V) (B : Fin 7 ↪ V) (apart : ∀ i j,A i≠B j)
    (cross : ∀ i j,G.Adj (A i) (B j)) : Nonempty (Kernel G) := by
  classical
  have empty : (Finset.univ.filter (fun ij : Fin 6 × Fin 7=>¬G.Adj (A ij.1) (B ij.2)))=∅ := by
    ext w
    simp [cross]
  refine ⟨⟨A,B,apart,?_⟩⟩
  change (Finset.univ.filter (fun ij : Fin 6 × Fin 7=>¬G.Adj (A ij.1) (B ij.2))).card≤3
  rw [empty,Finset.card_empty]
  decide

private theorem append_kernel {V : Type} {G : SimpleGraph V}
    (A B : Fin 6 ↪ V) (apart : ∀ i j,A i≠B j) (cross : ∀ i j,G.Adj (A i) (B j))
    (w : V) (awayA : w∉Set.range A) (awayB : w∉Set.range B)
    (full : ∀ i,G.Adj w (A i)) : Nonempty (Kernel G) := by
  let extended : Fin 7 ↪ V :=
    ⟨Fin.lastCases w B,by
      intro i j same
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast k =>
          have conflict : w=B k := by simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using same
          exact (awayB ⟨k,conflict.symm⟩).elim
      | cast k =>
        induction j using Fin.lastCases with
        | last =>
          have conflict : B k=w := by simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using same
          exact (awayB ⟨k,conflict⟩).elim
        | cast l =>
          exact congrArg Fin.castSucc (B.injective (by simpa using same))⟩
  apply complete_kernel A extended
  · intro i j
    induction j using Fin.lastCases with
    | last =>
      intro h
      change A i=Fin.lastCases w B (Fin.last 6) at h
      rw [Fin.lastCases_last] at h
      exact awayA ⟨i,h⟩
    | cast k =>
      change A i≠Fin.lastCases w B k.castSucc
      rw [Fin.lastCases_castSucc]
      exact apart i k
  intro i j
  induction j using Fin.lastCases with
  | last =>
    change G.Adj (A i) (Fin.lastCases w B (Fin.last 6))
    rw [Fin.lastCases_last]
    exact (full i).symm
  | cast k =>
    change G.Adj (A i) (Fin.lastCases w B k.castSucc)
    rw [Fin.lastCases_castSucc]
    exact cross i k

theorem kernel_of_cut {V : Type} [Fintype V] {G : SimpleGraph V} {R : Rim G}
    (cut : Cut G R) (large : 12<Fintype.card V)
    (connected : ∀ S : Set V,S.ncard<2 → (G.induce Sᶜ).Connected)
    (ceiling : CycleCeiling G) (minimum : ∀ v,6≤(G.neighborSet v).ncard) :
    Nonempty (Kernel G) := by
  classical
  have outsideIndependent {u v : V} (hu : u∉Set.range R.vertex) (hv : v∉Set.range R.vertex) :
      ¬G.Adj u v := by
    intro edge
    obtain ⟨i,j,ne,E,ear,long,clean⟩ := C13RimEars.from_edge R connected edge hu hv
    have surj : ∀ x∈Set.range R.vertex,∃ a,cut.label a=x := by
      rw [←cut.sameRange]
      exact fun _ member=>member
    obtain ⟨a,aEq⟩ := surj _ ⟨i,rfl⟩
    obtain ⟨b,bEq⟩ := surj _ ⟨j,rfl⟩
    have difference : b≠a := fun e=>ne (R.vertex.injective (aEq.symm.trans ((congrArg cut.label e).symm.trans bEq)))
    obtain ⟨P,path,length,within⟩ := C13RimTemplates.transport cut.label false cut.real b a difference (by simp)
    apply C13RimEars.forbidden R ceiling (fun e=>ne (R.vertex.injective e)) E (P.copy bEq aEq) ear clean
      (by simpa using path)
    · intro z hz
      rw [←cut.sameRange]
      exact within z (by simpa using hz)
    rw [Walk.length_copy,length]
    unfold C13RimTemplates.length
    split_ifs <;> omega
  obtain ⟨w,away⟩ : ∃ w : V,w∉Set.range cut.label := by
    by_contra! covered
    exact (not_le_of_gt large) (by simpa using Fintype.card_le_of_surjective cut.label (fun w=>covered w))
  have awayRim : w∉Set.range R.vertex := by rwa [←cut.sameRange]
  let A : Fin 6 ↪ V := ⟨fun i=>cut.label (i.castAdd 6),cut.label.injective.comp (Fin.castAdd_injective 6 6)⟩
  let B : Fin 6 ↪ V := ⟨fun i=>cut.label (i.natAdd 6),cut.label.injective.comp (Fin.natAdd_injective 6 6)⟩
  have apart (i j : Fin 6) : A i≠B j := by
    intro same
    have pos := congrArg Fin.val (cut.label.injective same)
    change i.val=6+j.val at pos
    have := i.isLt
    omega
  have crosses (i j : Fin 6) : G.Adj (A i) (B j) := by
    apply cut.real
    have left := i.isLt
    simp [C13RimTemplates.edge,left]
  have awayA : w∉Set.range A := fun ⟨i,e⟩=>away ⟨i.castAdd 6,e⟩
  have awayB : w∉Set.range B := fun ⟨i,e⟩=>away ⟨i.natAdd 6,e⟩
  have notMixed (i j : Fin 6) (left : G.Adj w (A i)) (right : G.Adj w (B j)) : False := by
    let E : G.Walk (A i) (B j) := .cons left.symm (.cons right .nil)
    have ePath : E.IsPath := by
      rw [Walk.isPath_def]
      change [A i,w,B j].Nodup
      simp [left.ne.symm,right.ne,apart i j]
    have clean : C13RimEars.Clean R E := by
      intro z mem within
      change z∈[A i,w,B j] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with atA | atW | atB
      · exact Or.inl atA
      · exact (awayRim (atW ▸ within)).elim
      exact Or.inr atB
    have different : j.natAdd 6≠i.castAdd 6 := fun e=>apart i j (congrArg cut.label e.symm)
    obtain ⟨P,path,len,within⟩ := C13RimTemplates.transport cut.label false cut.real
      (j.natAdd 6) (i.castAdd 6) different (by simp)
    apply C13RimEars.forbidden R ceiling (apart i j) E P ePath clean path
      (fun z mem=>cut.sameRange ▸ within z mem)
    change 13≤2+P.length
    rw [len]
    have hi := i.isLt
    simp [C13RimTemplates.length,hi]
  have exactA (included : ∀ z,G.Adj w z → z∈Set.range A) : ∀ i,G.Adj w (A i) := by
    have card : (Set.range A).ncard=6 := by simpa using Set.ncard_range_of_injective A.injective
    have full := Set.eq_of_subset_of_ncard_le (show G.neighborSet w⊆_ from fun _ e=>included _ e) (by have := minimum w;omega)
    intro i
    change A i∈G.neighborSet w
    rw [full]
    exact ⟨i,rfl⟩
  have exactB (included : ∀ z,G.Adj w z → z∈Set.range B) : ∀ i,G.Adj w (B i) := by
    have card : (Set.range B).ncard=6 := by simpa using Set.ncard_range_of_injective B.injective
    have full := Set.eq_of_subset_of_ncard_le (show G.neighborSet w⊆_ from fun _ e=>included _ e) (by have := minimum w;omega)
    intro i
    change B i∈G.neighborSet w
    rw [full]
    exact ⟨i,rfl⟩
  have hosted (z : V) (neighbour : G.Adj w z) : z∈Set.range A ∨ z∈Set.range B := by
    have onRim : z∈Set.range R.vertex :=
      Classical.byContradiction fun off=>outsideIndependent awayRim off neighbour
    rw [←cut.sameRange] at onRim
    obtain ⟨k,rfl⟩ := onRim
    induction k using (@Fin.addCases 6 6) with
    | left i => exact Or.inl ⟨i,rfl⟩
    | right j => exact Or.inr ⟨j,rfl⟩
  by_cases anyA : ∃ i,G.Adj w (A i)
  · obtain ⟨i,hit⟩ := anyA
    have allLeft (z : V) (adj : G.Adj w z) : z∈Set.range A := by
      rcases hosted z adj with left|⟨j,rfl⟩
      · exact left
      exact (notMixed i j hit adj).elim
    exact append_kernel A B apart crosses w awayA awayB (exactA allLeft)
  have allRight (z : V) (adj : G.Adj w z) : z∈Set.range B := by
    rcases hosted z adj with ⟨i,rfl⟩|right
    · exact (anyA ⟨i,adj⟩).elim
    exact right
  exact append_kernel B A (fun j i=>(apart i j).symm) (fun j i=>(crosses i j).symm)
    w awayB awayA (exactB allRight)

#print axioms cut_of_six
#print axioms kernel_of_cut
end Erdos556External.C13BipartiteRim
