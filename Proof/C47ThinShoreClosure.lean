module
import all Erdos556External.HamiltonConnectedClosure
import all Erdos556External.LayerRoutes
import all EvenSeparatorDeficit
import all Erdos556External.ActualCoreComponents

namespace Erdos556External.C47ThinShoreClosure
open Erdos556 SimpleGraph RamseyC9 Finset LayerRoutes EvenSeparatorInsertion OddWindows
open scoped Classical BigOperators
universe u
set_option autoImplicit false

private theorem addable {V : Type u} [Fintype V] (H : SimpleGraph V) (A U J : Finset V)
    {δ t c : Nat} (apartU : Disjoint A U) (apartJ : Disjoint A J) (separate : Disjoint U J)
    (jSize : J.card=2) (cover : ∀ x : V,x∈A ∨ x∈U ∨ x∈J)
    (inside : ∀ x∈A,δ≤(A.filter (H.Adj x)).card)
    (pure : ∀ x∈A,∀ y∈U,H.Adj x y) (portal : ∀ x∈J,A.card-c≤H.degree x)
    (cross : t≤δ+U.card+(A.card-c)) (bulk : t≤2*(δ+U.card+2)) (outer : t≤2*A.card)
    (incomplete : ¬∀ x y : V,x≠y → H.Adj x y) :
    ∃ x y : V,x≠y ∧ ¬H.Adj x y ∧ t≤H.degree x+H.degree y := by
  classical
  have usable (T : Finset V) (disjoint : Disjoint A T) (x : V) (onX : x∈A)
      (hits : ∀ y∈T,H.Adj x y) : δ+T.card≤H.degree x := by
    let N := A.filter (H.Adj x)
    have sep : Disjoint N T := disjoint_of_subset_left (filter_subset _ _) disjoint
    have included : N∪T⊆H.neighborFinset x := by
      intro y hy
      rw [mem_neighborFinset]
      rcases mem_union.mp hy with h | h
      · exact (mem_filter.mp h).2
      exact hits y h
    have cards := card_le_card included
    rw [card_union_of_disjoint sep,card_neighborFinset_eq_degree] at cards
    exact (Nat.add_le_add_right (inside x onX) _).trans cards
  by_cases missing : ∃ x∈A,∃ y∈J,¬H.Adj x y
  · obtain ⟨x,hx,y,hy,no⟩ := missing
    have ne : x≠y := fun equal=>Finset.disjoint_left.mp apartJ hx (equal.symm ▸ hy)
    have low := usable U apartU x hx (pure x hx)
    have high := portal y hy
    exact ⟨x,y,ne,no,by omega⟩
  push Not at missing
  have apart : Disjoint A (U∪J) := disjoint_union_right.mpr ⟨apartU,apartJ⟩
  have unionCard : (U∪J).card=U.card+2 := by rw [card_union_of_disjoint separate,jSize]
  have rich (x : V) (hx : x∈A) : δ+U.card+2≤H.degree x := by
    have lower := usable (U∪J) apart x hx (fun y hy =>
      (mem_union.mp hy).elim (pure x hx y) (missing x hx y))
    omega
  by_cases holes : ∃ x∈A,∃ y∈A,x≠y ∧ ¬H.Adj x y
  · obtain ⟨x,hx,y,hy,neq,no⟩ := holes
    have low := rich x hx
    have high := rich y hy
    exact ⟨x,y,neq,no,by omega⟩
  push Not at holes
  push Not at incomplete
  obtain ⟨x,y,ne,no⟩ := incomplete
  have across (a b : V) (ha : a∈A) (different : a≠b) : H.Adj a b := by
    rcases cover b with hb | hb | hb
    · exact holes a ha b hb different
    · exact pure a ha b hb
    exact missing a ha b hb
  have offX : x∉A := fun hx=>no (across x y hx ne)
  have offY : y∉A := fun hy=>no (across y x hy ne.symm).symm
  have loaded (z : V) (outside : z∉A) : A.card≤H.degree z := by
    rw [← card_neighborFinset_eq_degree]
    apply card_le_card
    intro a ha
    rw [mem_neighborFinset]
    exact (across a z ha (fun e=>outside (e ▸ ha))).symm
  have xLoad := loaded x offX
  have yLoad := loaded y offY
  exact ⟨x,y,ne,no,by omega⟩

private theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (A.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

private def liftEmbedding {n : Nat} {Q F : Finset (Fin n)} (sub : Q⊆F) : ↥Q ↪ ↥F where
  toFun z := ⟨z.val,sub z.property⟩
  inj' := by
    intro x y equal
    exact Subtype.ext (congrArg (fun z : ↥F=>z.val) equal)

private def lift {n : Nat} {Q F : Finset (Fin n)} (sub : Q⊆F) : Finset ↥F :=
  (Finset.univ : Finset ↥Q).map (liftEmbedding sub)

private theorem lift_mem {n : Nat} {Q F : Finset (Fin n)} (sub : Q⊆F) (x : ↥F) :
    x∈lift sub ↔ x.val∈Q := by
  constructor
  · intro hit
    obtain ⟨z,_,eq⟩ := mem_map.mp (show x∈Finset.univ.map (liftEmbedding sub) from hit)
    have key : z.val=x.val := congrArg (fun z : ↥F=>z.val) eq
    exact key ▸ z.property
  intro hit
  exact mem_map.mpr ⟨⟨x.val,hit⟩,mem_univ _,Subtype.ext rfl⟩

private theorem lift_card {n : Nat} {Q F : Finset (Fin n)} (sub : Q⊆F) : (lift sub).card=Q.card := by
  simp [lift]

private def induced {n : Nat} (G : Graph n) (F : Finset (Fin n)) : SimpleGraph ↥F :=
  (InitialCoreConnectivity.actualGraph G).induce {x : Fin n | x∈F}

private theorem transferred {n : Nat} (G : Graph n) {Q F : Finset (Fin n)} (sub : Q⊆F)
    (H : SimpleGraph ↥F) (retained : induced G F≤H) (x : ↥F) :
    (Q.filter (G.Adj x.val)).card≤((lift sub).filter (H.Adj x)).card := by
  classical
  let R := Q.filter (G.Adj x.val)
  have inside : R⊆F := (filter_subset _ _).trans sub
  rw [← lift_card inside]
  apply card_le_card
  intro y hy
  have original : y.val∈R := (lift_mem inside y).mp hy
  obtain ⟨onQ,edge⟩ := mem_filter.mp original
  exact mem_filter.mpr ⟨(lift_mem sub y).mpr onQ,retained edge⟩

private theorem pick {n r c : Nat} (G : Graph n) (A S : Finset (Fin n)) (u v : Fin n)
    (hu : u∈S) (hv : v∈S) (uv : u≠v) (room : r+2+c≤S.card)
    (budget : (∑ x∈S,(missed G A x).card)≤c) :
    ∃ U : Finset (Fin n),U⊆(S.erase u).erase v ∧ U.card=r ∧ ∀ x∈U,(missed G A x).card=0 := by
  classical
  let R := (S.erase u).erase v
  have vR : v∈S.erase u := mem_erase.mpr ⟨uv.symm,hv⟩
  have sizeR : R.card=S.card-2 := by
    simp only [R,card_erase_of_mem hu,card_erase_of_mem vR]
    omega
  let bad := R.filter (fun x=>(missed G A x).card≠0)
  let good := R.filter (fun x=>(missed G A x).card=0)
  have badSize : bad.card≤c := calc
    _ = ∑ _∈bad,1 := by simp
    _ ≤ ∑ x∈bad,(missed G A x).card := sum_le_sum (fun x hx=>Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2)
    _ ≤ ∑ x∈S,(missed G A x).card := sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))) (fun _ _ _=>Nat.zero_le _)
    _ ≤ c := budget
  have unionR : good∪bad=R := by
    ext z
    simp only [mem_union,good,bad,mem_filter]
    tauto
  have apart : Disjoint good bad := by
    apply Finset.disjoint_left.mpr
    intro z hz hbad
    have positive : (missed G A z).card≠0 := (mem_filter.mp hbad).2
    exact positive (mem_filter.mp hz).2
  have added : good.card+bad.card=R.card := (card_union_of_disjoint apart).symm.trans (congrArg Finset.card unionR)
  obtain ⟨U,subset,eq⟩ := exists_subset_card_eq (show r≤good.card by omega)
  exact ⟨U,subset.trans (filter_subset _ _),eq,fun x hx=>(mem_filter.mp (subset hx)).2⟩

theorem between {n r c δ : Nat} (G : Graph n) (A S : Finset (Fin n)) (u v : Fin n)
    (hu : u∈S) (hv : v∈S) (uv : u≠v) (apart : Disjoint A S) (room : r+2+c≤S.card)
    (minimum : ∀ x∈A,δ≤G.degreeIn A.toList x)
    (budget : (∑ x∈S,(missed G A x).card)≤c)
    (cross : A.card+r+3≤δ+r+(A.card-c)) (bulk : A.card+r+3≤2*(δ+r+2))
    (outer : A.card+r+3≤2*A.card) :
    Nonempty (Route G.Adj (A∪S).toList (A.card+r+1) u v) := by
  classical
  obtain ⟨U,choice,uSize,pure⟩ := pick G A S u v hu hv uv room budget
  let J : Finset (Fin n) := {u,v}
  have jSize : J.card=2 := card_pair uv
  let F := A∪U∪J
  have inU : U⊆S := choice.trans ((erase_subset _ _).trans (erase_subset _ _))
  have inJ : J⊆S := by
    intro z hz
    have cases : z=u ∨ z=v := by simpa [J] using hz
    exact cases.elim (fun e=>e.symm ▸ hu) (fun e=>e.symm ▸ hv)
  have apU : Disjoint A U := disjoint_of_subset_right inU apart
  have apJ : Disjoint A J := disjoint_of_subset_right inJ apart
  have sep : Disjoint U J := by
    apply Finset.disjoint_left.mpr
    intro z inU inJ
    have inR := choice inU
    have cases : z=u ∨ z=v := by simpa [J] using inJ
    rcases cases with rfl | rfl
    · exact (mem_erase.mp (mem_erase.mp inR).2).1 rfl
    exact (mem_erase.mp inR).1 rfl
  have fCard : F.card=A.card+r+2 := by
    unfold F
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨apJ,sep⟩),card_union_of_disjoint apU,uSize,jSize]
  have coverA : A⊆F := (subset_union_left (s₂:=U)).trans (subset_union_left (s₂:=J))
  have coverU : U⊆F := (subset_union_right (s₁:=A)).trans (subset_union_left (s₂:=J))
  have coverJ : J⊆F := subset_union_right
  let A' := lift coverA
  let U' := lift coverU
  let J' := lift coverJ
  have apartU : Disjoint A' U' := Finset.disjoint_left.mpr (fun {x} ax ux =>
    Finset.disjoint_left.mp apU ((lift_mem coverA x).mp ax) ((lift_mem coverU x).mp ux))
  have apartJ : Disjoint A' J' := Finset.disjoint_left.mpr (fun {x} ax jx =>
    Finset.disjoint_left.mp apJ ((lift_mem coverA x).mp ax) ((lift_mem coverJ x).mp jx))
  have separate : Disjoint U' J' := Finset.disjoint_left.mpr (fun {x} ux jx =>
    Finset.disjoint_left.mp sep ((lift_mem coverU x).mp ux) ((lift_mem coverJ x).mp jx))
  have covers (x : ↥F) : x∈A' ∨ x∈U' ∨ x∈J' := by
    rcases mem_union.mp x.property with left | right
    · rcases mem_union.mp left with a | b
      · exact Or.inl ((lift_mem coverA x).mpr a)
      exact Or.inr (Or.inl ((lift_mem coverU x).mpr b))
    exact Or.inr (Or.inr ((lift_mem coverJ x).mpr right))
  have sized : Fintype.card ↥F=A.card+r+2 := by simpa using fCard
  have dimA : A'.card=A.card := lift_card coverA
  have dimU : U'.card=r := (lift_card coverU).trans uSize
  have dimJ : J'.card=2 := (lift_card coverJ).trans jSize
  let u' : ↥F := ⟨u,coverJ (by simp [J])⟩
  let v' : ↥F := ⟨v,coverJ (by simp [J])⟩
  have diff : u'≠v' := fun eq=>uv (congrArg Subtype.val eq)
  obtain ⟨W⟩ := HamiltonConnectedClosure.prescribed (induced G F) (by omega) u' v' diff (by
    intro H retained incomplete
    have inside (x : ↥F) (ax : x∈A') : δ≤(A'.filter (H.Adj x)).card := by
      have low := minimum x.val ((lift_mem coverA x).mp ax)
      rw [degree_card] at low
      exact low.trans (transferred G coverA H retained x)
    have complete (x : ↥F) (ax : x∈A') (y : ↥F) (uy : y∈U') : H.Adj x y := by
      apply retained
      change G.Adj x.val y.val
      by_contra! missing
      have atMiss : x.val∈missed G A y.val := missed_iff.mpr ⟨(lift_mem coverA x).mp ax,
        fun hit=>missing (G.symmetric hit)⟩
      have positive := card_pos.mpr ⟨x.val,atMiss⟩
      have zero := pure y.val ((lift_mem coverU y).mp uy)
      omega
    have portal (y : ↥F) (onY : y∈J') : A'.card-c≤H.degree y := by
      have onS : y.val∈S := inJ ((lift_mem coverJ y).mp onY)
      have fee : (missed G A y.val).card≤c := by
        have separated := sum_erase_add S (fun x=>(missed G A x).card) onS
        omega
      have slots : A⊆(A.filter (G.Adj y.val))∪missed G A y.val := by
        intro z az
        by_cases link : G.Adj y.val z
        · exact mem_union_left _ (mem_filter.mpr ⟨az,link⟩)
        exact mem_union_right _ (missed_iff.mpr ⟨az,link⟩)
      have count := (card_le_card slots).trans (card_union_le _ _)
      have liftCount := transferred G coverA H retained y
      change (A.filter (G.Adj y.val)).card≤(A'.filter (H.Adj y)).card at liftCount
      have inNeigh : (A'.filter (H.Adj y))⊆H.neighborFinset y := by
        intro x h
        rw [mem_neighborFinset]
        exact (mem_filter.mp h).2
      have edges := card_le_card inNeigh
      rw [card_neighborFinset_eq_degree] at edges
      omega
    apply addable H A' U' J' apartU apartJ separate dimJ covers inside complete portal _ _ _ incomplete
    · rwa [dimA,dimU,sized]
    · rwa [dimU,sized]
    rwa [dimA,sized])
  have dim : A.card+r+1+1=Fintype.card ↥F := by omega
  let label : Fin (A.card+r+1+1) → Fin n := fun i=>(W.vertex (Fin.cast dim i)).val
  have once : Function.Injective label := by
    intro i j same
    have pair := W.vertex.injective (Subtype.ext same)
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card ↥F)=>k.val) pair)
  let P : Path G.Adj (A.card+r+1+1) := by
    refine ⟨label,once,?_⟩
    intro i
    have small := i.isLt
    exact W.edge i.val (by omega)
  have start : label ⟨0,by omega⟩=u := congrArg Subtype.val W.starts
  have finish : label ⟨A.card+r+1,by omega⟩=v := by
    unfold label
    have index : Fin.cast dim (⟨A.card+r+1,by omega⟩ : Fin (A.card+r+1+1))=
        ⟨Fintype.card ↥F-1,by omega⟩ := Fin.ext (by simp;omega)
    rw [index,W.ends]
  have supported (i : Fin (A.card+r+1+1)) : label i∈(A∪S).toList := by
    apply mem_toList.mpr
    have member : label i∈F := (W.vertex (Fin.cast dim i)).property
    rcases mem_union.mp member with left | right
    · exact (mem_union.mp left).elim (mem_union_left _) (fun use=>mem_union_right _ (inU use))
    exact mem_union_right _ (inJ right)
  exact ⟨⟨P,start,finish,supported⟩⟩

#print axioms between
end Erdos556External.C47ThinShoreClosure
