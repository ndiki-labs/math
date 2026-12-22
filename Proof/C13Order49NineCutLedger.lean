module
public meta import Lean.PrivateName
import all C13Order49NineCutRecruit
import all C13Order49RichCutLow
import all C13ColourOrder49NoSingleCut

/-! The nine-edge core forces vertices with multiple attachments on
one shore to have disjoint neighbourhoods on the other. The
defect count pays for those vertices in the actual partition. -/
namespace Erdos556External.C13Order49NineCutLedger

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation edge_count)
open C13Order49NineCutModel
open C13RimCutContacts (count)
open C13BipartiteDefects (side oriented defects sideList)
open C13BipartiteThreePath (neighbors neighbors_card neighbors_spec)
open C13Order47AttachmentSums (charge cap complement)
open C13Order49AnchorWindows (contacts contact_iff)
open C13PathsOnDisjointSets (On connect closes)
open C13PentagonPartitionBudget (block)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

macro "rowTotal%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "coreLift%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order49AnchorWindows name.getId))

private theorem contacts_exact {n m : Nat} (G : Graph n) (P Q : Rim G 5)
    (F : Fin m ↪ Fin n) (A : Fin 10 ↪ Fin n)
    (whole : Set.range A=Set.range P.vertices∪Set.range Q.vertices)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices)) (w : Fin m) :
    (contacts G A (F w)).card=charge P F w+charge Q F w := by
  classical
  let X := (touches P (F w)).map P.vertices
  let Y := (touches Q (F w)).map Q.vertices
  have separate : Disjoint X Y := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hy
    exact Set.disjoint_left.mp apart ⟨i,rfl⟩ ⟨j,eq⟩)
  have same : (contacts G A (F w)).map A=X∪Y := by
    ext x
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
      have anchor : A a∈Set.range P.vertices∪Set.range Q.vertices := whole ▸ ⟨a,rfl⟩
      have adjacent := (relation G).symmetric ((contact_iff G A _ a).mp ha)
      rcases anchor with ⟨i,e⟩|⟨j,e⟩
      · exact Finset.mem_union.mpr (.inl (Finset.mem_map.mpr ⟨i,(touches_iff P _ _).mpr (e.symm ▸ adjacent),e⟩))
      exact Finset.mem_union.mpr (.inr (Finset.mem_map.mpr ⟨j,(touches_iff Q _ _).mpr (e.symm ▸ adjacent),e⟩))
    intro h
    obtain ⟨here,edge⟩ : x∈Set.range P.vertices∪Set.range Q.vertices ∧ (relation G).Adj x (F w) := by
      rcases Finset.mem_union.mp h with hx|hy
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact ⟨.inl ⟨i,rfl⟩,(touches_iff P _ _).mp hi⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨.inr ⟨j,rfl⟩,(touches_iff Q _ _).mp hj⟩
    rw [←whole] at here
    obtain ⟨a,rfl⟩ := here
    exact Finset.mem_map.mpr ⟨a,(contact_iff G A _ _).mpr ((relation G).symmetric edge),rfl⟩
  rw [←Finset.card_map A,same,Finset.card_union_of_disjoint separate]
  simp [X,Y,charge]

private theorem across_two {m : Nat} (H : RamseyC9.Graph m) {x y z : Fin m}
    (xy : x≠y) (xz : x≠z) (yz : y≠z) (hx : H.Adj x z) (hy : H.Adj y z) :
    Nonempty (H.SimplePath 2 y x) := by
  let f : Fin 3→Fin m := ![y,z,x]
  refine ⟨⟨f,?_,rfl,rfl,?_⟩⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [f,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  intro i
  fin_cases i
  · exact hy
  exact H.symmetric hx

private theorem distinct_rows {n m : Nat} (G : Graph n) (P Q : Rim G 5)
    (F : Fin m ↪ Fin n) (W : C13Order49NineCutRecruit.Witness P Q)
    (apart : Disjoint (Set.range W.label) (Set.range F))
    (avoid : ¬G.ContainsCycle 13) (part : Fin m→Bool) (c : Bool)
    {x y : Fin m} (ne : x≠y) (hx : 2≤(contacts G W.label (F x)).card)
    (hy : 2≤(contacts G W.label (F y)).card) :
    Disjoint (neighbors (relation (G.induced F F.injective)) part c x)
      (neighbors (relation (G.induced F F.injective)) part c y) := by
  classical
  let H := relation (G.induced F F.injective)
  let A := W.label
  change 2≤(contacts G A (F x)).card at hx
  change 2≤(contacts G A (F y)).card at hy
  apply Finset.disjoint_left.mpr
  intro z zx zy
  have edgeX : H.Adj x z := (neighbors_spec.mp zx).2
  have edgeY : H.Adj y z := (neighbors_spec.mp zy).2
  have xz : x≠z := fun e=>H.loopless x (e.symm ▸ edgeX)
  have yz : y≠z := fun e=>H.loopless y (e.symm ▸ edgeY)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<(contacts G A (F x)).card)
  obtain ⟨b₁,hb₁,b₂,hb₂,diff⟩ := Finset.one_lt_card.mp (by omega : 1<(contacts G A (F y)).card)
  obtain ⟨b,hb,ab⟩ : ∃ b∈contacts G A (F y),a≠b := by
    by_cases eq : a=b₁
    · exact ⟨b₂,hb₂,eq.symm ▸ diff⟩
    exact ⟨b₁,hb₁,eq⟩
  obtain ⟨r⟩ := hamiltonian_path W.mode a b ab
  obtain ⟨s⟩ := across_two H ne xz yz edgeX edgeY
  let C := (coreLift% Erdos556External.C13Order49AnchorWindows.lift_core) G (core W.mode) A @W.embed r
  let L : On (relation G) 2 (F y) (F x) (Set.range F) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced F F.injective s,fun i=>⟨s.vertex i,rfl⟩⟩
  let joined := connect C L apart ((relation G).symmetric ((contact_iff G A _ _).mp hb))
  exact avoid (closes G joined ((contact_iff G A _ _).mp ha))

private theorem paid_side {n m : Nat} (G : Graph n) (P Q : Rim G 5)
    (F : Fin m ↪ Fin n) (W : C13Order49NineCutRecruit.Witness P Q)
    (apart : Disjoint (Set.range W.label) (Set.range F))
    (avoid : ¬G.ContainsCycle 13) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y) :
    let H := relation (G.induced F F.injective)
    let U := (side part c).filter (fun x=>2≤(contacts G W.label (F x)).card)
    U.card*(side part (!c)).card≤(side part (!c)).card+
      ((side part c).card*(side part (!c)).card-H.edgeCount) := by
  classical
  intro H U
  let N := neighbors H part c
  have subset : U.biUnion N⊆side part (!c) := fun z hz=>by
    obtain ⟨x,_,near⟩ := Finset.mem_biUnion.mp hz
    exact (neighbors_spec.mp near).1
  have pairs : Set.PairwiseDisjoint ↑U N := by
    intro x hx y hy ne
    exact distinct_rows G P Q F W apart avoid part c ne
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have nb := Finset.card_le_card subset
  rw [Finset.card_biUnion pairs] at nb
  have sumN : (∑ x∈U,(N x).card)=(∑ x∈U,H.degreeIn (sideList part (!c)) x) :=
    Finset.sum_congr rfl (fun x _=>neighbors_card H part c x)
  rw [sumN] at nb
  have charge := Finset.sum_congr (s₁:=U) rfl
    (fun x _=>(rowTotal% Erdos556External.C13BipartiteDefects.row_total) H part c x)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at charge
  have all := oriented H part proper c
  have paid := Finset.sum_le_sum_of_subset (f:=fun x=>(defects H part c x).card)
    (Finset.filter_subset _ _ : U⊆side part c)
  change (∑ x∈U,H.degreeIn (sideList part (!c)) x)+(∑ x∈U,(defects H part c x).card)=
    U.card*(side part (!c)).card at charge
  change (∑ x∈U,(defects H part c x).card)≤(∑ x∈side part c,(defects H part c x).card) at paid
  omega

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (chain : C13TerminalChain.Chain G m F [5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (block P F)=Finset.univ)
    (rich : 9≤count (P 0) (P 1))
    (lo : 52≤380-(G.induced F F.injective).edgeCount)
    (hi : 380-(G.induced F F.injective).edgeCount≤124) : G.edgeCount≤391 := by
  classical
  let X := P 0
  let Y := P 1
  let J := G.induced F F.injective
  let H := relation J
  let d := 380-J.edgeCount
  have dis : Disjoint (Set.range X.vertices) (Set.range Y.vertices) := apart (by decide)
  have top : count X Y≤10 := by
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
    exact C13PentagonCutMatching.count_at_most_ten G X Y short dis
  by_cases modest : d≤71
  · exact C13Order49RichCutLow.excludes G F short avoid part c proper left right P
      @apart clean cover ((by decide : 2≤9).trans rich) top lo modest
  obtain ⟨W⟩ := C13Order49NineCutRecruit.realize G X Y short dis rich
  have sep : Disjoint (Set.range W.label) (Set.range F) := by
    rw [W.whole,Set.disjoint_union_left]
    exact ⟨clean 0,clean 1⟩
  let U := (side part c).filter (fun x=>2≤(contacts G W.label (F x)).card)
  let V := (side part (!c)).filter (fun x=>2≤(contacts G W.label (F x)).card)
  have hE : H.edgeCount=J.edgeCount := edge_count _
  have payU := paid_side G X Y F W sep avoid part c proper
  have payV := paid_side G X Y F W sep avoid part (!c) proper
  change U.card*(side part (!c)).card≤(side part (!c)).card+
      ((side part c).card*(side part (!c)).card-H.edgeCount) at payU
  change V.card*(side part (!!c)).card≤(side part (!!c)).card+
      ((side part (!c)).card*(side part (!!c)).card-H.edgeCount) at payV
  rw [left,right,hE] at payU
  rw [Bool.not_not,left,right,hE] at payV
  change U.card*20≤20+d at payU
  change V.card*19≤19+d at payV
  let all := Finset.univ.filter (fun x=>2≤(contacts G W.label (F x)).card)
  have same : all=U∪V := by
    ext x
    simp only [all,U,V,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,C13BipartiteDefects.member]
    cases part x <;> cases c <;> simp
  have disUV : Disjoint U V := C13Order46ShoreRoutes.opposite_disjoint part c
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have capUV : all.card=U.card+V.card := by rw [same,Finset.card_union_of_disjoint disUV]
  let chargeBoth (i : Fin m) := charge X F i+charge Y F i
  have perVertex (i : Fin m) : chargeBoth i≤1+(if i∈all then 3 else 0) := by
    have raw : chargeBoth i≤4 := Nat.add_le_add (cap G X F short (clean 0) i) (cap G Y F short (clean 1) i)
    by_cases big : i∈all
    · simpa [big] using raw
    have small : ¬2≤chargeBoth i := by
      have eq := contacts_exact G X Y F W.label W.whole dis i
      intro h
      apply big
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ h⟩
    simp only [ite_eq_right big,Nat.add_zero]
    omega
  have shot := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>perVertex i)
  have exactPay : (∑ i : Fin m,(1+(if i∈all then 3 else 0)))=m+3*(U.card+V.card) := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Finset.card_univ,
      Fintype.card_fin,←Finset.sum_filter]
    have filtered : Finset.univ.filter (fun i=>i∈all)=all := by ext i;simp
    rw [filtered,Finset.sum_const,Nat.nsmul_eq_mul,capUV,Nat.mul_comm 3]
  rw [exactPay] at shot
  have size : m=39 := by
    have h := C13TerminalCharges.Chain.size chain
    change 49=m+10 at h
    omega
  have bill := oriented H part proper c
  rw [left,right,hE] at bill
  change J.edgeCount+_=380 at bill
  have actual := C13LateTwoWindowLedger.exact_cuts G P F short @apart clean cover
  change G.edgeCount≤J.edgeCount+10+count X Y+(∑ x,chargeBoth x) at actual
  have numeric : ∀ e : Fin 125,72≤e.val→
      400-e.val+39+3*(1+e.val/20+(1+e.val/19))≤391 := by decide +kernel
  have u := (Nat.le_div_iff_mul_le (by decide : 0<20)).mpr payU
  have v := (Nat.le_div_iff_mul_le (by decide : 0<19)).mpr payV
  change d≤124 at hi
  have uBound : U.card≤1+d/20 := by omega
  have vBound : V.card≤1+d/19 := by omega
  let i : Fin 125 := ⟨d,by omega⟩
  have lowerBound : (72 : Nat) ≤ Fin.val i := by
    change (72 : Nat) ≤ d
    omega
  have ceil := numeric i lowerBound
  change 400-d+39+3*(1+d/20+(1+d/19))≤391 at ceil
  omega

#print axioms excludes
end Erdos556External.C13Order49NineCutLedger
