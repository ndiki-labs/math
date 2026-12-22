module
public meta import Lean.PrivateName
import all Even20Q3NoFansCut6
import all Odd31ThreeFanData

namespace Erdos556External.C36Q3NoFansCut
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd31ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

macro "c36ThreeCutFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even20Q3NoFansCut6 name.getId))

theorem exclude {V : Type u} [Fintype V] {p δ links : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (absent : ¬OutsideExtension P Q)
    (r : Fin 4) (center : r=1 ∨ r=2)
    (D : Set (Exterior P Q apart))
    [Fintype ↥D] (enough : contacts P (Q.vertex r)+contacts Q (Q.vertex r)+Fintype.card ↥D<δ)
    (keep : Finset (Fin (p+1)))
    (safe : ∀ i∈keep,∀ z : Exterior P Q apart,
      G.Adj (Q.vertex r) z.val.val → ¬G.Adj z.val.val (P.vertex i))
    (covered : ∀ z : Exterior P Q apart,z∉D → ∃ s,G.Adj (Q.vertex s) z.val.val)
    (clear : ∀ (s : Fin 4) (z : Exterior P Q apart),z∉D → r≠s →
      G.Adj (Q.vertex r) z.val.val → ¬G.Adj (Q.vertex s) z.val.val)
    (few : p+2+Fintype.card ↥D<links+keep.card) :
    False := by
  classical
  let Z := Exterior P Q apart
  let missValue (z : ↥D) := z.val.val.val
  let removedPath := (Finset.univ \ keep).map ⟨P.vertex,P.injective⟩
  let cut : Set V := ((removedPath : Set V) ∪ {Q.vertex r}) ∪ Set.range missValue
  have cutCount : cut.ncard<links := by
    have missInj : Function.Injective missValue := fun _ _ eq=>Subtype.ext (Subtype.ext (Subtype.ext eq))
    have first := Set.ncard_union_le (removedPath : Set V) ({Q.vertex r} : Set V)
    have total := Set.ncard_union_le ((removedPath : Set V) ∪ ({Q.vertex r} : Set V)) (Set.range missValue)
    rw [Set.ncard_coe_finset,Set.ncard_singleton] at first
    rw [Set.ncard_range_of_injective missInj,Nat.card_eq_fintype_card] at total
    have size : removedPath.card+keep.card=p+1 := by
      dsimp only [removedPath]
      rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      have room := (Finset.card_le_univ keep).trans_eq (Fintype.card_fin _)
      omega
    have count := total.trans (Nat.add_le_add_right first _)
    change cut.ncard ≤ removedPath.card+1+Fintype.card ↥D at count
    omega
  let Left (a : ↥cutᶜ) := ∃ z : Z,z.val.val=a.val ∧ G.Adj (Q.vertex r) z.val.val
  have uncovered (u : ↥cutᶜ) (z : Z) (same : z.val.val=u.val) : z∉D :=
    fun hit=>u.property (.inr ⟨⟨z,hit⟩,same⟩)
  have step (u v : ↥cutᶜ) (edge : (G.induce cutᶜ).Adj u v) (onLeft : Left u) : Left v := by
    obtain ⟨a,au,adjA⟩ := onLeft
    by_cases onQ : ∃ s : Fin 4,Q.vertex s=v.val
    · obtain ⟨s,same⟩ := onQ
      have ne : r≠s := by
        intro e
        apply v.property
        exact .inl (.inr (Set.mem_singleton_iff.mpr (same.symm.trans (congrArg Q.vertex e.symm))))
      exfalso
      apply clear s a (uncovered u a au) ne adjA
      rw [au,same]
      exact (show G.Adj u.val v.val from edge).symm
    have freshP (i : Fin (p+1)) : P.vertex i≠v.val := by
      intro equal
      by_cases kept : i∈keep
      · apply safe i kept a adjA
        rw [au,equal]
        exact edge
      apply v.property
      exact .inl (.inl (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,kept⟩,equal⟩))
    let b : Z := ⟨⟨v.val,freshP⟩,fun s eq=>onQ ⟨s,congrArg Subtype.val eq⟩⟩
    obtain ⟨s,adjB⟩ := covered b (uncovered v b rfl)
    by_cases same : r=s
    · subst s
      exact ⟨b,rfl,adjB⟩
    have ab : G.Adj a.val.val b.val.val := by rw [au];exact edge
    exact (absent ((c36ThreeCutFact% Erdos556External.Even20Q3NoFansCut6.cross) G P Q apart r s center same a b ab adjA adjB)).elim
  let core : Outside P := ⟨Q.vertex r,fun i=>apart i r⟩
  have delta := minimum (Q.vertex r)
  rw [ShortWindowDetours.two_path_degree_split G P Q apart core,
    exterior_rows G P Q apart (fun _=>core) 0] at delta
  change δ≤contacts P (Q.vertex r)+contacts Q (Q.vertex r)+
    Fintype.card {z : Z // G.Adj (Q.vertex r) z.val.val} at delta
  have remains : ∃ u : {z : Z // G.Adj (Q.vertex r) z.val.val},u.val∉D := by
    by_contra! all
    let put (u : {z : Z // G.Adj (Q.vertex r) z.val.val}) : ↥D := ⟨u.val,all u⟩
    have room := Fintype.card_le_of_injective put (fun _ _ eq=>Subtype.ext (congrArg (fun z : ↥D=>z.val) eq))
    omega
  obtain ⟨u,available⟩ := remains
  have notCutU : u.val.val.val∉cut := by
    rintro ((inOmit|eq)|⟨z,eq⟩)
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp inOmit
      exact u.val.val.property i eq
    · exact u.val.property r (Subtype.ext (Set.mem_singleton_iff.mp eq).symm)
    have same : z.val=u.val := Subtype.ext (Subtype.ext eq)
    exact available (same ▸ z.property)
  have notCutV : Q.vertex 0∉cut := by
    rintro ((inOmit|eq)|⟨z,eq⟩)
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp inOmit
      exact apart i 0 eq
    · have same := Q.injective (Set.mem_singleton_iff.mp eq)
      rcases center with rfl|rfl <;> contradiction
    exact z.val.property 0 (Subtype.ext eq.symm)
  let a : ↥cutᶜ := ⟨u.val.val.val,notCutU⟩
  let b : ↥cutᶜ := ⟨Q.vertex 0,notCutV⟩
  obtain ⟨walk⟩ := (connected cut cutCount).preconnected a b
  have stays {a b : ↥cutᶜ} (route : (G.induce cutᶜ).Walk a b) : Left a → Left b := by
    induction route with
    | nil => exact id
    | @cons a b c edge suffix ih => exact fun left=>ih (step a b edge left)
  obtain ⟨v,hit,_⟩ := stays walk ⟨u.val,rfl,u.property⟩
  exact v.property 0 (Subtype.ext hit.symm)

#print axioms exclude
end Erdos556External.C36Q3NoFansCut
