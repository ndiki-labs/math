module
public meta import Lean.PrivateName
import all Erdos556External.EvenSeparatorLengths116
import all Erdos556External.EvenTriangleRecruitment116
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Lean

/-! Christian Hissibini. Count native oriented edges by the true two
component cut. In the narrow high-root-length regime this gives enough
density on the larger component itself. -/
namespace Erdos556External.EvenSeparatorDensity116

open SimpleGraph Erdos556 RamseyC9 EvenRelaxedCore116 EvenSeparatorStructure116
open EvenSeparatorLengths116
open scoped BigOperators Classical
set_option autoImplicit false

macro "separatorDensityFact%" owner:ident name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore owner.getId name.getId))

private theorem cut_edges {k : Nat}
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K) :
    2*(coreGraph K).edgeFinset.card≤
      2*cut.B.toSimpleGraph.edgeFinset.card+
      (Nat.card cut.A+cut.removed.ncard)*(Nat.card cut.A+cut.removed.ncard-1)+
      2*(cut.removed.ncard*Nat.card cut.B) := by
  classical
  let V := {v : Fin (8*k-3) // v∈K.vertices}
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
      simpa only [←Nat.card_eq_fintype_card] using ActualCoreComponents.complement_order side
    have full := ActualCoreComponents.family_order K.vertices K.distinct
    have mass := cut.mass
    rw [←Nat.card_eq_fintype_card (α := X)]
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

/-- Above the minimum-degree range, the real larger component has
twice as many edges as required by the rooted average-degree bound. -/
theorem enough_edges {k : Nat} (large : 116≤k)
    {colour : Erdos556.EdgeColouring (8*k-3)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (K : Core k colour symmetric blue) (cut : FirstSeparator K)
    (above : D K-5<lower k (Nat.card cut.A)) :
    (k+4)*Nat.card cut.B<2*cut.B.toSimpleGraph.edgeFinset.card := by
  obtain ⟨aLimit,_,bLimit,_⟩ := high_lower_bounds large K cut above
  have few := cut.few
  let s := K.vertices.length
  let a := Nat.card cut.A
  let m := Nat.card cut.B
  let t := cut.removed.ncard
  have aBound : a+t≤k+27 := by dsimp only [a,t];omega
  have Bbound : m≤3*k-13 := bLimit
  have cross := Nat.mul_le_mul (show t≤25 from few) Bbound
  have aboveBase : base k≤s := by dsimp only [base,s];have h := K.lower;omega
  have growth :=
    (separatorDensityFact% Erdos556External.EvenCutAtMostOne116 Erdos556External.EvenCutAtMostOne116.ramp_growth)
      large (Nat.le_refl (base k)) aboveBase
  have origin :=
    (separatorDensityFact% Erdos556External.EvenCutAtMostOne116 Erdos556External.EvenCutAtMostOne116.origin_balance)
      large
  have outside := Nat.mul_le_mul aBound (show a+t-1≤k+26 by omega)
  have want := Nat.mul_le_mul_left (k+4) Bbound
  have cutCount := cut_edges K cut
  change 2*(coreGraph K).edgeFinset.card≤2*cut.B.toSimpleGraph.edgeFinset.card+
    (a+t)*(a+t-1)+2*(t*m) at cutCount
  have coreCount :
      ceiling k s<(coreGraph K).edgeFinset.card := by
    rw [(separatorDensityFact% Erdos556External.EvenTriangleRecruitment116 Erdos556External.EvenTriangleRecruitment116.actual_edges) K]
    exact K.above
  have bound :
      2*(ceiling k (base k)+1)≤2*cut.B.toSimpleGraph.edgeFinset.card+
        (k+27)*(k+26)+50*(3*k-13) := by
    have commute : 2*(25*(3*k-13))=50*(3*k-13) := by ring
    rw [←commute]
    omega
  have value : (base k : ℤ)=4*(k : ℤ)-3 := by unfold base;omega
  have balance : (ceiling k (base k) : ℤ)+3*(k : ℤ)=(k : ℤ)*(base k : ℤ)+2 := by exact_mod_cast origin
  rw [value] at balance
  have largeZ : 116≤(k : ℤ) := by exact_mod_cast large
  have huge : (k : ℤ)*((k : ℤ)-116)≥0 := mul_nonneg (by omega) (by omega)
  have gap :
      (k+4)*(3*k-13)+(k+27)*(k+26)+50*(3*k-13)<2*(ceiling k (base k)+1) := by
    apply Int.ofNat_lt.mp
    push_cast [Nat.cast_sub (show 13≤3*k by omega)]
    linarith only [huge,balance,largeZ]
  change (k+4)*m<2*cut.B.toSimpleGraph.edgeFinset.card
  omega

#check enough_edges
#print axioms enough_edges

end Erdos556External.EvenSeparatorDensity116
