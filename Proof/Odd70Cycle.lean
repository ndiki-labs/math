module
import all Odd70Advance
import all Erdos556External.OddRamp76Seed

/-! Christian Hissibini, private. The late ramp excludes odd cycles
from the bipartite alternative. The standard path runs in the actual
deleted graph and retains the original odd seed in both closures. -/
namespace Erdos556External.Odd70Cycle

open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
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

private theorem advance {V : Type} [Fintype V] {m δ sectors t p : Nat} (G : SimpleGraph V)
    (lower : 70≤m) (upper : m≤71) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5) (order : 4*m+1≤Fintype.card V)
    (stock : Odd70RampLateAdvance.degreeFloor m sectors+5≤δ)
    (surplus : Fintype.card V+Odd70RampLateAdvance.surplus sectors+15≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<8*sectors+6 → (G.induce Sᶜ).Connected)
    (T : OddBase G t) (B : Bicycle T p) (before : p+t+1<2*m+1) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (p+t+1+d) := by
  classical
  by_contra absent
  have maximal : Maximal B := by
    intro d one two witness
    exact absent ⟨d,one,two,witness⟩
  let D := T.deleted
  have few : D.ncard≤5 := T.deleted_few
  have minimum' (v : ↥(Dᶜ)) : δ-D.ncard≤degree (G.induce Dᶜ).Adj v := by
    have old := minimum v.val
    have loss := degree_after_deletion G D v
    omega
  have complement := complement_order D
  have connected' := CoupledPathComponents.connected_after_deletion G
    (k := 8*sectors+1) (allowance := 5) connected D few
  have positive := T.positive
  have margin : 17≤Odd70RampLateAdvance.surplus sectors := by
    rcases choice with rfl | rfl | rfl <;> decide
  have compatible : Fintype.card ↥(Dᶜ)+21≤4*(δ-D.ncard) ∨
      (∀ x y z,(G.induce Dᶜ).Adj x y → (G.induce Dᶜ).Adj x z → ¬(G.induce Dᶜ).Adj y z) := by
    by_cases short : t≤2
    · left
      have count : D.ncard=2*t-1 := deleted_count T
      omega
    right
    intro x y z edges radial opposite
    exact no_triangle G T (by omega) x.val y.val z.val edges radial opposite
  exact B.nonextendible maximal (Odd70Advance.extend (G.induce Dᶜ) lower upper choice (by omega)
    (by omega) (by omega) (by omega) minimum' connected' compatible B.standardDeleted B.long)

theorem cycle_or_bipartite {V : Type} [Fintype V] {m δ sectors : Nat} (G : SimpleGraph V)
    (lower : 70≤m) (upper : m≤71) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5) (order : 4*m+1≤Fintype.card V)
    (stock : Odd70RampLateAdvance.degreeFloor m sectors+5≤δ)
    (surplus : Fintype.card V+Odd70RampLateAdvance.surplus sectors+15≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<8*sectors+6 → (G.induce Sᶜ).Connected)
    :
    (∃ part : V→Bool,∀ x y,G.Adj x y → part x≠part y) ∨
      (labelled G).HasCycleLength (2*m+1) := by
  classical
  have minDegree : m+10≤δ := by
    unfold Odd70RampLateAdvance.degreeFloor at stock
    split at stock <;> omega
  rcases ModerateOddSeed.base_or_bipartite G minimum (by omega) with proper | ⟨t,⟨T⟩⟩
  · exact Or.inl proper
  have connectedEarly (S : Set V) (few : S.ncard<8) : (G.induce Sᶜ).Connected := by
    apply connected S
    rcases choice with rfl | rfl | rfl <;> omega
  have margin : 17≤Odd70RampLateAdvance.surplus sectors := by
    rcases choice with rfl | rfl | rfl <;> decide
  obtain ⟨p,short,⟨B⟩⟩ := OddRamp76Seed.short_bicycle G minimum (by omega) (by omega)
    (fun S few => connectedEarly S (by omega)) T
  let start := p+t+1
  have initial : HasLength G start := ⟨t,p,T,⟨B⟩,rfl⟩
  have initialUpper : start≤(2*m+1)+1 := by have cap := T.small;dsimp only [start];omega
  have successor : ∀ n : Nat,HasLength G n → n<2*m+1 →
      ∃ d : Nat,1≤d ∧ d≤2 ∧ HasLength G (n+d) := by
    intro n witness before
    obtain ⟨t',p',T',⟨B'⟩,same⟩ := witness
    obtain ⟨d,one,two,after⟩ := advance G lower upper choice order stock surplus minimum connected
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
end Erdos556External.Odd70Cycle
