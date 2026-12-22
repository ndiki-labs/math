module
import all Erdos556External.OddFixedSeparatorLengths188
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini, private. Count the darts of the actual core
according to the larger component, its complement and the true separator.
Above the rooted minimum degree this gives the dense induced core bound. -/
namespace Erdos556External.OddFixedSeparatorDensity188

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore VariableInitialPaths
open OddFixedSeparator188 OddFixedSeparatorLengths188
open scoped BigOperators Classical
set_option autoImplicit false

private theorem actual_edges {N m : Nat} {colour : Erdos556.EdgeColouring N}
    {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3} (H : Core m 22 colour symmetric blue) :
    ((coreGraph H).edgeFinset.card : Nat) = (colourGraph colour symmetric blue).edgeCountIn H.vertices := by
  classical
  let xs := H.vertices
  let G := colourGraph colour symmetric blue
  let V := {v : Fin N // v∈xs}
  let label : Fin xs.length → V := fun i =>
    ⟨BoolDomainTransport.label xs i,List.getElem_mem i.isLt⟩
  have injective : Function.Injective label := by
    intro i j same
    exact BoolDomainTransport.label_injective xs H.distinct (congrArg Subtype.val same)
  have onto : Function.Surjective label := by
    intro v
    obtain ⟨i,inside,same⟩ := List.mem_iff_getElem.1 v.property
    exact ⟨⟨i,inside⟩,Subtype.ext same⟩
  let labels := Equiv.ofBijective label ⟨injective,onto⟩
  have row (v : V) : (coreGraph H).degree v = G.degreeIn xs v.val := by
    rw [← card_neighborSet_eq_degree]
    have same : Fintype.card ↥((coreGraph H).neighborSet v) =
        TwoPathExtension.degree ((InitialCoreConnectivity.actualGraph G).induce {v | v∈xs}).Adj v :=
      Fintype.card_congr (Equiv.refl ↥((coreGraph H).neighborSet v))
    exact same.trans (ActualCoreComponents.family_degree G xs H.distinct v)
  have enumeration : (List.finRange xs.length).map (BoolDomainTransport.label xs)=xs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,BoolDomainTransport.label] <;> rfl
  have sum : (∑ v : V,(coreGraph H).degree v) = (xs.map (G.degreeIn xs)).sum := by
    calc
      _ = ∑ i : Fin xs.length,(coreGraph H).degree (labels i) :=
        (Fintype.sum_equiv labels _ _ (fun _ => rfl)).symm
      _ = ∑ i : Fin xs.length,G.degreeIn xs (BoolDomainTransport.label xs i) :=
        Finset.sum_congr rfl (fun i _ => row (labels i))
      _ = ((List.finRange xs.length).map fun i => G.degreeIn xs (BoolDomainTransport.label xs i)).sum := by
        rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
      _ = _ := by
        change (List.map ((G.degreeIn xs) ∘ BoolDomainTransport.label xs) (List.finRange xs.length)).sum=_
        rw [← List.map_map,enumeration]
  have counted := G.degree_sum xs
  rw [(coreGraph H).sum_degrees_eq_twice_card_edges] at sum
  change (xs.map (G.degreeIn xs)).sum=2*G.edgeCountIn xs at counted
  change (coreGraph H).edgeFinset.card=G.edgeCountIn xs
  omega

private theorem cut_edges {m : Nat}
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K) :
    2*(coreGraph K).edgeFinset.card≤
      2*cut.B.toSimpleGraph.edgeFinset.card+
      (Nat.card cut.A+cut.removed.ncard)*(Nat.card cut.A+cut.removed.ncard-1)+
      2*(cut.removed.ncard*Nat.card cut.B) := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let G := coreGraph K
  let S := cut.removed
  let B := cut.B
  let H := B.toSimpleGraph
  let side : Set V := {v | ∃ out : v∉S,(⟨v,out⟩ : ↥(Sᶜ))∈B.supp}
  let X := ↥(sideᶜ)
  let C : SimpleGraph X := ⊤
  let lift (v : V) (placed : v∈side) : B :=
    ⟨⟨v,Classical.choose placed⟩,Classical.choose_spec placed⟩
  have atSide (v : B) : v.val.val∈side := ⟨v.val.property,v.property⟩
  let sideEquiv : B ≃ ↥side :=
    { toFun := fun v => ⟨v.val.val,atSide v⟩
      invFun := fun v => lift v.val v.property
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have sideCount : side.ncard=Nat.card B := by
    rw [←Nat.card_coe_set_eq]
    exact (Nat.card_congr sideEquiv).symm
  have outsideCount : Fintype.card X=Nat.card cut.A+S.ncard := by
    have total : Nat.card X+side.ncard=Nat.card V := by
      simpa only [← Nat.card_eq_fintype_card] using ActualCoreComponents.complement_order side
    have full := ActualCoreComponents.family_order K.vertices K.distinct
    have mass := cut.mass
    rw [← Nat.card_eq_fintype_card (α := X)]
    rw [Nat.card_eq_fintype_card (α := V)] at total
    change Fintype.card V=K.vertices.length at full
    rw [sideCount] at total
    dsimp only [B,S] at *
    omega
  have reachesSeparator {v w : V} (yes : v∈side) (no : w∉side) (edge : G.Adj v w) : w∈S := by
    by_contra! outside
    obtain ⟨before,belongs⟩ := yes
    have current : (G.induce Sᶜ).Adj ⟨v,before⟩ ⟨w,outside⟩ := edge
    exact no ⟨outside,(B.mem_supp_congr_adj current).1 belongs⟩
  let buckets := H.Dart ⊕ (C.Dart ⊕ (Bool×(S×B)))
  let encode (d : G.Dart) : buckets :=
    if ha : d.fst∈side then
      if hb : d.snd∈side then .inl ⟨(lift d.fst ha,lift d.snd hb),d.adj⟩
      else .inr (.inr (true,⟨d.snd,reachesSeparator ha hb d.adj⟩,lift d.fst ha))
    else
      if hb : d.snd∈side then
        .inr (.inr (false,⟨d.fst,reachesSeparator hb ha d.adj.symm⟩,lift d.snd hb))
      else
        .inr (.inl ⟨(⟨d.fst,ha⟩,⟨d.snd,hb⟩),by
          change (⟨d.fst,ha⟩ : X)≠⟨d.snd,hb⟩
          exact fun equal => d.fst_ne_snd (congrArg Subtype.val equal)⟩)
  let decode : buckets → V×V
    | .inl d => (d.fst.val.val,d.snd.val.val)
    | .inr (.inl d) => (d.fst.val,d.snd.val)
    | .inr (.inr (true,s,v)) => (v.val.val,s.val)
    | .inr (.inr (false,s,v)) => (s.val,v.val.val)
  have preserve (d : G.Dart) : decode (encode d)=d.toProd := by
    unfold encode
    split_ifs <;> rfl
  have once : Function.Injective encode := by
    intro d e same
    apply Dart.ext
    exact (preserve d).symm.trans ((congrArg decode same).trans (preserve e))
  have outsideDarts : Fintype.card C.Dart=Fintype.card X*(Fintype.card X-1) := by
    rw [C.dart_card_eq_sum_degrees]
    have fullDegree (v : X) : C.degree v=Fintype.card X-1 :=
      (C.degree_eq_card_sub_one v).2 (fun _ different => different)
    simp only [fullDegree,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
  have count := Fintype.card_le_of_injective encode once
  simp only [buckets,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at count
  rw [G.dart_card_eq_twice_card_edges,H.dart_card_eq_twice_card_edges,outsideDarts,outsideCount,
    Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card (α := B)] at count
  simpa only [Nat.add_assoc] using count


theorem surplus {m : Nat} (large : 184≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core m 22 colour symmetric blue) (cut : FirstSeparator K)
    (above : D K-6<lower m (Nat.card cut.A)) :
    (Nat.card cut.B+2)^2+(lower m (Nat.card cut.A))^2<4*cut.B.toSimpleGraph.edgeFinset.card := by
  obtain ⟨aLimit,_,bLimit,lenLimit⟩ := high_lower_bounds large K cut above
  let a := Nat.card cut.A
  let b := Nat.card cut.B
  let t := cut.removed.ncard
  let ell := lower m a
  let e := cut.B.toSimpleGraph.edgeFinset.card
  have few : t≤29 := cut.few
  have small := Nat.mul_le_mul (show a+t≤m+31 by omega)
    (show a+t-1≤m+30 by omega)
  have cross : t*b≤29*(3*m-12) := Nat.mul_le_mul few bLimit
  have read := cut_edges K cut
  change 2*(coreGraph K).edgeFinset.card≤2*e+(a+t)*(a+t-1)+2*(t*b) at read
  rw [actual_edges K] at read
  have base := base_value m 22 (by omega)
  have ramp := VariableSmallCutBudget.ceiling_growth m 22 (4*m) K.vertices.length
    (Nat.le_refl _) (by have := K.lower;omega)
  have ahead := K.above
  have graph : 4*m*m+1≤(colourGraph colour symmetric blue).edgeCountIn K.vertices := by omega
  have sizeB := Nat.mul_le_mul (show b+2≤3*m-10 by omega) (show b+2≤3*m-10 by omega)
  have sizeL : ell*ell≤(m+2)*(m+2) := Nat.mul_le_mul lenLimit lenLimit
  have gap : (3*m-10)^2+(m+2)^2+2*((m+31)*(m+30))+116*(3*m-12)<4*(4*m*m+1) := by
    apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 10≤3*m by omega),Nat.cast_sub (show 12≤3*m by omega)]
    have geo : 0≤(m : Int)*((m : Int)-184) := mul_nonneg (by omega) (by omega)
    have high : (184 : Int)≤m := by omega
    nlinarith only [geo,high]
  simp only [pow_two] at gap ⊢
  change (b+2)*(b+2)+ell*ell<4*e
  omega

#print axioms surplus

end Erdos556External.OddFixedSeparatorDensity188
