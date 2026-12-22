module
import all Odd59Advance
import all Erdos556External.OddRamp76Seed

/-! Adapted for C125/C127 from Odd64Cycle (Christian Hissibini), private. The late ramp excludes odd cycles
from the bipartite alternative. The standard path runs in the actual
deleted graph and retains the original odd seed in both closures. -/
namespace Erdos556External.Odd59CycleMargin31

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
set_option autoImplicit false

private theorem deleted_count {V:Type} [Fintype V] {G:SimpleGraph V} {t:Nat}
    (T:OddBase G t):T.deleted.ncard=2*t-1 := by
  classical
  let a:Fin (2*t+1):=⟨0,by omega⟩
  let b:Fin (2*t+1):=⟨t,by omega⟩
  let A:Finset (Fin (2*t+1)):=(Finset.univ.erase a).erase b
  have different:b≠a := by
    intro same
    have values:=congrArg Fin.val same
    change t=0 at values
    have h:=T.positive
    omega
  have first:=Finset.card_erase_add_one (s:=Finset.univ) (a:=a) (Finset.mem_univ a)
  have hb:b∈Finset.univ.erase a:=by simp [different]
  have last:=Finset.card_erase_add_one (s:=Finset.univ.erase a) (a:=b) hb
  have equal:{j:Fin (2*t+1)|j.val≠0 ∧ j.val≠t}=(A:Set (Fin (2*t+1))) := by
    apply Set.ext
    intro j
    change (j.val≠0 ∧ j.val≠t) ↔ j∈A
    constructor
    · rintro ⟨zero,middle⟩
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ j⟩⟩
      · intro same
        exact middle (congrArg Fin.val same)
      · intro same
        exact zero (congrArg Fin.val same)
    · intro member
      obtain ⟨notB,inFirst⟩:=Finset.mem_erase.mp member
      obtain ⟨notA,_⟩:=Finset.mem_erase.mp inFirst
      exact ⟨fun h=>notA (Fin.ext h),fun h=>notB (Fin.ext h)⟩
  have counted:T.deleted.ncard=A.card := by
    rw [OddBase.deleted,equal,Set.ncard_image_of_injective _ T.path.injective,Set.ncard_coe_finset]
  simp only [Finset.card_univ,Fintype.card_fin] at first
  change A.card+1=(Finset.univ.erase a).card at last
  omega

private theorem no_triangle {V : Type} {t : Nat} (G : SimpleGraph V)
    (T : OddBase G t) (seed : 2≤t) (x y z : V)
    (xy : G.Adj x y) (xz : G.Adj x z) : ¬G.Adj y z := by
  intro yz
  let R : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [x,y,z]
    ⟨by simp [List.nodup_cons,xy.ne,xz.ne,yz.ne],.cons xy (.cons yz (.single _))⟩ rfl
  have small := T.shortest 1 (by omega) R xz.symm
  omega

private theorem degree_after_deletion_avoiding {V : Type} [Fintype V]
    (G : SimpleGraph V) (D : Set V) (x : ↥(Dᶜ))
    (omitted : V) (inside : omitted∈D) (absent : ¬G.Adj x.val omitted) :
    degree G.Adj x.val≤degree (G.induce Dᶜ).Adj x+(D.ncard-1) := by
  classical
  let old := {y : V // G.Adj x.val y}
  let remaining := {y : ↥(Dᶜ) // (G.induce Dᶜ).Adj x y}
  let removed := D \ {omitted}
  let send : old → Sum remaining removed := fun y =>
    if h : y.val∈D then
      .inr ⟨y.val,h,fun same => absent (by simpa only [Set.mem_singleton_iff.mp same] using y.property)⟩
    else
      .inl ⟨⟨y.val,h⟩,y.property⟩
  let physical : Sum remaining removed → V := Sum.elim (fun y=>y.val.val) Subtype.val
  have agree (y : old) : physical (send y)=y.val := by
    dsimp only [send]
    split_ifs <;> rfl
  have injective : Function.Injective send := by
    intro u v same
    exact Subtype.ext ((agree u).symm.trans ((congrArg physical same).trans (agree v)))
  have count := Fintype.card_le_of_injective send injective
  rw [Fintype.card_sum] at count
  have size : Fintype.card removed=D.ncard-1 := by
    rw [Set.fintypeCard_eq_ncard]
    exact Set.ncard_sdiff_singleton_of_mem inside
  rw [size] at count
  exact count

private theorem saved_at_base_three {V : Type} [Fintype V] (G : SimpleGraph V)
    (T : OddBase G 3) (x : ↥(T.deletedᶜ)) :
    degree G.Adj x.val≤degree (G.induce T.deletedᶜ).Adj x+(T.deleted.ncard-1) := by
  let a : V := T.path.vertex 1
  let b : V := T.path.vertex 2
  have aIn : a∈T.deleted := ⟨1,by decide,rfl⟩
  have bIn : b∈T.deleted := ⟨2,by decide,rfl⟩
  have link : G.Adj a b := T.path.step 1
  by_cases edge : G.Adj x.val a
  · have miss : ¬G.Adj x.val b := fun next => no_triangle G T (by decide) _ _ _ edge next link
    exact degree_after_deletion_avoiding G T.deleted x b bIn miss
  exact degree_after_deletion_avoiding G T.deleted x a aIn edge

private theorem advance {V : Type} [Fintype V] {m δ t p : Nat} (G : SimpleGraph V)
    (lower : 59≤m) (upper : m≤59) (order : 4*m+1≤Fintype.card V)
    (stock : m+10≤δ)
    (surplus : Fintype.card V+31≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<30 → (G.induce Sᶜ).Connected)
    (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<2*m+1) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  let D := T.deleted
  have few : D.ncard≤5 := T.deleted_few
  let loss := if t≤2 then D.ncard else D.ncard-1
  have minimum' (v : ↥(Dᶜ)) : δ-loss≤degree (G.induce Dᶜ).Adj v := by
    have old := minimum v.val
    by_cases short : t≤2
    · have lost := degree_after_deletion G D v
      simp only [loss,short,ite_true]
      omega
    have small := T.small
    have equal : t=3 := by omega
    subst t
    have lost := saved_at_base_three G T v
    simp only [loss,show ¬3≤2 by decide,ite_false]
    change degree G.Adj v.val≤degree (G.induce Dᶜ).Adj v+(D.ncard-1) at lost
    omega
  have complement := complement_order D
  have connected' := CoupledPathComponents.connected_after_deletion G
    (k := 25) (allowance := 5) connected D few
  have positive := T.positive
  have small := T.small
  have count : D.ncard=2*t-1 := deleted_count T
  have lossBound : loss≤4 := by dsimp only [loss];split_ifs <;> omega
  have usefulDensity : Fintype.card ↥(Dᶜ)+17≤4*(δ-loss) := by
    dsimp only [loss]
    split_ifs <;> omega
  have compatible : Fintype.card ↥(Dᶜ)+21≤4*(δ-loss) ∨
      (∀ x y z,(G.induce Dᶜ).Adj x y → (G.induce Dᶜ).Adj x z → ¬(G.induce Dᶜ).Adj y z) := by
    by_cases short : t≤2
    · left
      simp only [loss,short,ite_true]
      omega
    right
    intro x y z edges radial opposite
    exact no_triangle G T (by omega) x.val y.val z.val edges radial opposite
  exact B.nonextendible maximal (Odd59Advance.extend (G.induce Dᶜ) lower upper (by omega)
    (by omega) (by omega) usefulDensity (by omega) minimum' connected' compatible B.standardDeleted B.long)

theorem cycle_or_bipartite {V : Type} [Fintype V] {m δ : Nat} (G : SimpleGraph V)
    (lower : 59≤m) (upper : m≤59) (order : 4*m+1≤Fintype.card V)
    (stock : m+10≤δ)
    (surplus : Fintype.card V+31≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<30 → (G.induce Sᶜ).Connected)
    :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  have connectedEarly (S : Set V) (few : S.ncard<8) : (G.induce Sᶜ).Connected := by
    apply connected S
    omega
  obtain ⟨p,short,⟨B⟩⟩ := OddRamp76Seed.short_bicycle G minimum (by omega) (by omega)
    (fun S few => connectedEarly S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G lower upper order stock surplus minimum connected
      T' B' (by omega)
    exact ⟨d,one,two,by simpa only [same] using after⟩
  obtain ⟨n,low,high,witness⟩ := BicycleAdvance.reach_window successor initial initialUpper
  obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
  have pair := BicycleCyclePair.cycles T' B'
  have final : n=2*m+1 ∨ n=2*m+2 := by omega
  right
  rcases final with exactSize | nextSize
  · simpa only [same,exactSize] using pair.2
  · have corrected : p'+t'=2*m+1 := by omega
    simpa only [corrected] using pair.1

#check cycle_or_bipartite
#print axioms cycle_or_bipartite
end Erdos556External.Odd59CycleMargin31
