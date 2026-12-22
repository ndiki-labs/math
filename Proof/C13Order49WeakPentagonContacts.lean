module
public meta import Lean.PrivateName
import all C13Order49PureTwoEnvelope

/-! At most one edge joins the two pentagons. A shore of
seventeen vertices with prescribed returns leaves no room for a
single shared attachment anchor on either pentagon. -/
namespace Erdos556External.C13Order49WeakPentagonContacts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open C13Order47AttachmentSums (charge cap)
open C13Order49JointShoreRoutes (Same)
open C13BipartiteBlock (StableCap)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

macro "oneCutAnchor%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TwoPentagonTerminalClosure name.getId))
macro "attachmentSum%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order47AttachmentSums name.getId))

private theorem anchors {n m : Nat} (G : Graph n) (P : Rim G 5) (F : Fin m ↪ Fin n)
    (U : Finset (Fin m)) (clean : Disjoint (Set.range P.vertices) (Set.range F))
    (avoid : ¬G.ContainsCycle 13) (paths : Same (relation (G.induced F F.injective)) U) :
    (∃ a : Fin 5,∀ x∈U,touches P (F x)⊆{a}) ∨
    (∃ z∈U,0<charge P F z ∧ ∀ x∈U,x≠z→touches P (F x)=∅) := by
  classical
  have same {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) {a b : Fin 5}
      (ha : a∈touches P (F x)) (hb : b∈touches P (F y)) : a=b :=
    C13TerminalPentagonAnchors.coincide G P F clean avoid
      (.inl ⟨paths x hx y hy ne 8 (by decide) (by decide) (by decide),
        paths x hx y hy ne 10 (by decide) (by decide) (by decide)⟩)
      ((touches_iff P _ _).mp ha) ((touches_iff P _ _).mp hb)
  by_cases entry : ∃ x∈U,(touches P (F x)).Nonempty
  · obtain ⟨x,hx,a,ha⟩ := entry
    by_cases second : ∃ y∈U,y≠x ∧ (touches P (F y)).Nonempty
    · obtain ⟨y,hy,ne,b,hb⟩ := second
      refine .inl ⟨a,fun z hz j hj=>Finset.mem_singleton.mpr ?_⟩
      by_cases eq : z=x
      · subst z
        exact (same hx hy ne.symm hj hb).trans (same hx hy ne.symm ha hb).symm
      exact same hz hx eq hj ha
    refine .inr ⟨x,hx,Finset.card_pos.mpr ⟨a,ha⟩,fun y hy ne=>?_⟩
    exact Finset.not_nonempty_iff_eq_empty.mp (fun yes=>second ⟨y,hy,ne,yes⟩)
  exact .inl ⟨0,fun x hx i hi=>(entry ⟨x,hx,i,hi⟩).elim⟩

private theorem bounded_support {n m : Nat} (G : Graph n) (P : Rim G 5) (F : Fin m ↪ Fin n)
    (U : Finset (Fin m)) (clean : Disjoint (Set.range P.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (paths : Same (relation (G.induced F F.injective)) U) :
    ∃ B : Finset (Fin 5),B.card≤2 ∧ ∀ x∈U,touches P (F x)⊆B := by
  rcases anchors G P F U clean avoid paths with ⟨a,h⟩|⟨z,hz,_,h⟩
  · exact ⟨{a},by simp,h⟩
  refine ⟨touches P (F z),cap G P F short clean z,fun x hx=>?_⟩
  by_cases eq : x=z
  · subst x
    exact Finset.Subset.refl _
  rw [h x hx eq]
  exact Finset.empty_subset _

private theorem edge_anchor {n : Nat} (G : Graph n) (P Q : Rim G 5) (small : count P Q≤1) :
    ∃ u : Fin 5,∀ i j,i≠u→¬(relation G).Adj (P.vertices i) (Q.vertices j) := by
  by_cases present : 0<count P Q
  · obtain ⟨u,v,link⟩ := C13Order48TwoConnectedRims.aBridge G P Q present
    exact ⟨u,fun i j ne edge=>ne
      ((oneCutAnchor% Erdos556External.C13TwoPentagonTerminalClosure.unique_cut) G P Q small edge link).1⟩
  refine ⟨0,fun i j _ edge=>?_⟩
  have hj := (touches_iff Q (P.vertices i) j).mpr ((relation G).symmetric edge)
  have low := Finset.card_pos.mpr (⟨j,hj⟩ : (touches Q (P.vertices i)).Nonempty)
  have paid := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i=>(touches Q (P.vertices i)).card) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  change _≤count P Q at paid
  omega

private theorem independent_indices : ∀ S : Finset (Fin 5),3≤S.card→
    ∃ i∈S,∃ j∈S,i≠j ∧ Erdos556.next i≠j ∧ Erdos556.next j≠i := by
  decide +kernel

private theorem pair_on_rim {n : Nat} (G : Graph n) (P : Rim G 5) (short : MissingShorterOdd G 5)
    (S : Finset (Fin 5)) (size : 3≤S.card) :
    ∃ T⊆S,T.card=2 ∧ ∀ x∈T,∀ y∈T,¬(relation G).Adj (P.vertices x) (P.vertices y) := by
  classical
  obtain ⟨x,hx,y,hy,diff,forward,back⟩ := independent_indices S size
  have absent : ¬(relation G).Adj (P.vertices x) (P.vertices y) := by
    have h := chord_absent G P (by decide) short x y forward back
    change ¬G.adj (P.vertices x) (P.vertices y)=true
    simp [h]
  refine ⟨{x,y},by intro i hi; simpa using (show i∈S from by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi;rcases hi with rfl|rfl <;> assumption),by simp [diff],fun a ha b hb=>?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (relation G).loopless _
  · exact absent
  · exact fun hit=>absent ((relation G).symmetric hit)
  exact (relation G).loopless _

private theorem has_stable_four {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (U : Finset (Fin m)) (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (small : count P Q≤1)
    (uIndependent : ∀ x∈U,∀ y∈U,¬(relation (G.induced F F.injective)).Adj x y)
    (size : 17≤U.card) (stable : StableCap (relation G) 20)
    (a : Fin 5) (one : ∀ x∈U,touches P (F x)⊆{a})
    (B : Finset (Fin 5)) (b : B.card≤2) (two : ∀ x∈U,touches Q (F x)⊆B) : False := by
  classical
  obtain ⟨u,uc⟩ := edge_anchor G P Q small
  let X := (Finset.univ : Finset (Fin 5))\{a,u}
  let Y := (Finset.univ : Finset (Fin 5))\B
  have xStock : 3≤X.card := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ ({a,u}:Finset (Fin 5)))
    have cap : ({a,u}:Finset (Fin 5)).card≤2 := Finset.card_insert_le _ _
    simp only [Finset.card_univ,Fintype.card_fin] at h
    change 3≤((Finset.univ : Finset (Fin 5))\{a,u}).card
    omega
  have yStock : 3≤Y.card := by
    have h := Finset.card_sdiff_of_subset (Finset.subset_univ B)
    simp only [Finset.card_univ,Fintype.card_fin] at h
    change 3≤((Finset.univ : Finset (Fin 5))\B).card
    omega
  obtain ⟨S,sSub,sSize,sIndependent⟩ := pair_on_rim G P short X xStock
  obtain ⟨T,tSub,tSize,tIndependent⟩ := pair_on_rim G Q short Y yStock
  let A := S.map P.vertices
  let D := T.map Q.vertices
  let W := U.map F
  have subrange {k : Nat} (Z : Finset (Fin k)) (e : Fin k ↪ Fin n) : ↑(Z.map e)⊆Set.range e :=
    fun x hx=>by obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hx;exact ⟨i,eq⟩
  have ad : Disjoint A D := Finset.disjoint_left.mpr fun x hx hy=>
    Set.disjoint_left.mp apart (subrange S _ hx) (subrange T _ hy)
  have aw : Disjoint A W := Finset.disjoint_left.mpr fun x hx hy=>
    Set.disjoint_left.mp pc (subrange S _ hx) (subrange U _ hy)
  have dw : Disjoint D W := Finset.disjoint_left.mpr fun x hx hy=>
    Set.disjoint_left.mp qc (subrange T _ hx) (subrange U _ hy)
  have freeP (i : Fin 5) (hi : i∈S) (x : Fin m) (hx : x∈U) :
      ¬(relation G).Adj (P.vertices i) (F x) := by
    intro edge
    have banned := (Finset.mem_sdiff.mp (sSub hi)).2
    exact banned (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp (one x hx ((touches_iff P _ _).mpr edge)))))
  have freeQ (i : Fin 5) (hi : i∈T) (x : Fin m) (hx : x∈U) :
      ¬(relation G).Adj (Q.vertices i) (F x) :=
    fun edge=>(Finset.mem_sdiff.mp (tSub hi)).2 (two x hx ((touches_iff Q _ _).mpr edge))
  have freeCross (i : Fin 5) (hi : i∈S) (j : Fin 5) :
      ¬(relation G).Adj (P.vertices i) (Q.vertices j) :=
    uc i j (fun eq=>(Finset.mem_sdiff.mp (sSub hi)).2 (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr eq))))
  have independentAll (x : Fin n) (hx : x∈(A∪D)∪W) (y : Fin n) (hy : y∈(A∪D)∪W) :
      ¬(relation G).Adj x y := by
    simp only [Finset.mem_union] at hx hy
    rcases hx with (hx|hx)|hx <;> rcases hy with (hy|hy)|hy <;>
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx <;> obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    · exact sIndependent i hi j hj
    · exact freeCross i hi j
    · exact freeP i hi j hj
    · exact fun link=>freeCross j hj i ((relation G).symmetric link)
    · exact tIndependent i hi j hj
    · exact freeQ i hi j hj
    · exact fun link=>freeP j hj i hi ((relation G).symmetric link)
    · exact fun link=>freeQ j hj i hi ((relation G).symmetric link)
    exact uIndependent i hi j hj
  have result := stable ((A∪D)∪W) independentAll
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨aw,dw⟩),
    Finset.card_union_of_disjoint ad] at result
  simp only [A,D,W,Finset.card_map,sSize,tSize] at result
  omega

theorem charge_of_large {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (U : Finset (Fin m)) (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (small : count P Q≤1)
    (uIndependent : ∀ x∈U,∀ y∈U,¬(relation (G.induced F F.injective)).Adj x y)
    (size : 17≤U.card) (stable : StableCap (relation G) 20)
    (paths : Same (relation (G.induced F F.injective)) U) :
    0<(∑ x∈U,charge P F x) ∧ (∑ x∈U,charge P F x)≤2 := by
  rcases anchors G P F U pc avoid paths with ⟨a,h⟩|⟨x,hx,positive,other⟩
  · obtain ⟨B,b,hB⟩ := bounded_support G Q F U qc short avoid paths
    exact (has_stable_four G P Q F U apart pc qc short small uIndependent size stable a h B b hB).elim
  have tally := (attachmentSum% Erdos556External.C13Order47AttachmentSums.one_vertex)
    U (charge P F) hx (fun y hy ne=>by
      change (touches P (F y)).card=0
      rw [other y hy ne,Finset.card_empty])
  rw [tally]
  exact ⟨positive,cap G P F short pc x⟩

#print axioms charge_of_large
end Erdos556External.C13Order49WeakPentagonContacts
