module
import all Odd31ThreeFanData

namespace Erdos556External.Even20Q3NoFansCut6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd31ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

private def crossEdges (r s : Fin 4) : Edges :=
  [(0,1),(1,2),(2,3),(Fin.castAdd 2 r,4),(Fin.castAdd 2 s,5),(4,5)]

private def crossRoute (r s : Fin 4) : List Tag :=
  match r.val,s.val with
  | 1,0 => [0,5,4,1,2,3]
  | 1,2 => [0,1,4,5,2,3]
  | 1,3 => [0,1,4,5,3]
  | 2,0 => [0,5,4,2,3]
  | 2,1 => [0,1,5,4,2,3]
  | 2,3 => [0,1,2,4,5,3]
  | _,_ => []

private theorem certified : ∀ (r s : Fin 4),(r=1 ∨ r=2) → r≠s →
    Detour (q:=3) (0:Tag) 3 (crossRoute r s) (link (crossEdges r s)) := by decide +kernel

private theorem cross {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (r s : Fin 4) (center : r=1 ∨ r=2) (different : r≠s)
    (u v : Exterior P Q apart) (uv : G.Adj u.val.val v.val.val)
    (ru : G.Adj (Q.vertex r) u.val.val) (sv : G.Adj (Q.vertex s) v.val.val) :
    OutsideExtension P Q := by
  let label := labels u v
  have leftLabel (i : Fin 4) : label (Fin.castAdd 2 i)=Q.vertex i :=
    Fin.append_left Q.vertex (fun k=>(extras u v k).val.val) i
  have rightLabel (i : Fin 2) : label (Fin.natAdd 4 i)=(extras u v i).val.val :=
    Fin.append_right Q.vertex (fun k=>(extras u v k).val.val) i
  have distinct : u≠v := fun eq=>G.irrefl (eq ▸ uv)
  have direct (a b : Tag) (hit : (a,b)∈crossEdges r s) : G.Adj (label a) (label b) := by
    simp only [crossEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Q.step 0
    · exact Q.step 1
    · exact Q.step 2
    · change G.Adj (label (Fin.castAdd 2 r)) (label (Fin.natAdd 4 (0 : Fin 2)))
      rw [leftLabel,rightLabel]
      exact ru
    · change G.Adj (label (Fin.castAdd 2 s)) (label (Fin.natAdd 4 (1 : Fin 2)))
      rw [leftLabel,rightLabel]
      exact sv
    exact uv
  exact Odd35LocalRoute.extend G P Q label (labels_inj u v distinct) (away u v) 0 3
    (label_first u v) (label_last u v) (crossRoute r s) (link (crossEdges r s))
    (certified r s center different) (fun i j hit=>hit.elim (direct i j) (fun e=>(direct j i e).symm))

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (absent : ¬OutsideExtension P Q)
    (r : Fin 4) (center : r=1 ∨ r=2)
    (D : Set (Exterior P Q apart))
    [Fintype ↥D] (enough : p+4+Fintype.card ↥D<δ)
    (covered : ∀ z : Exterior P Q apart,z∉D → ∃ s,G.Adj (Q.vertex s) z.val.val)
    (clear : ∀ (s : Fin 4) (z : Exterior P Q apart),z∉D → r≠s →
      G.Adj (Q.vertex r) z.val.val → ¬G.Adj (Q.vertex s) z.val.val)
    (few : p+2+Fintype.card ↥D<25) :
    False := by
  classical
  let Z := Exterior P Q apart
  let missValue (z : ↥D) := z.val.val.val
  let cut : Set V := (Set.range P.vertex ∪ {Q.vertex r}) ∪ Set.range missValue
  have cutCount : cut.ncard<25 := by
    have missInj : Function.Injective missValue := fun _ _ eq=>Subtype.ext (Subtype.ext (Subtype.ext eq))
    have first := Set.ncard_union_le (Set.range P.vertex) ({Q.vertex r} : Set V)
    have total := Set.ncard_union_le (Set.range P.vertex ∪ ({Q.vertex r} : Set V)) (Set.range missValue)
    rw [Set.ncard_range_of_injective P.injective,Nat.card_fin,Set.ncard_singleton] at first
    rw [Set.ncard_range_of_injective missInj,Nat.card_eq_fintype_card] at total
    exact (total.trans (Nat.add_le_add_right first _)).trans_lt (by omega)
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
    have freshP (i : Fin (p+1)) : P.vertex i≠v.val :=
      fun eq=>v.property (.inl (.inl ⟨i,eq⟩))
    let b : Z := ⟨⟨v.val,freshP⟩,fun s eq=>onQ ⟨s,congrArg Subtype.val eq⟩⟩
    obtain ⟨s,adjB⟩ := covered b (uncovered v b rfl)
    by_cases same : r=s
    · subst s
      exact ⟨b,rfl,adjB⟩
    have ab : G.Adj a.val.val b.val.val := by rw [au];exact edge
    exact (absent (cross G P Q apart r s center same a b ab adjA adjB)).elim
  let core : Outside P := ⟨Q.vertex r,fun i=>apart i r⟩
  have delta := minimum (Q.vertex r)
  have pin := contacts_bound P (Q.vertex r)
  have qin := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q r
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
    rintro ((⟨i,eq⟩|eq)|⟨z,eq⟩)
    · exact u.val.val.property i eq
    · exact u.val.property r (Subtype.ext (Set.mem_singleton_iff.mp eq).symm)
    have same : z.val=u.val := Subtype.ext (Subtype.ext eq)
    exact available (same ▸ z.property)
  have notCutV : Q.vertex 0∉cut := by
    rintro ((⟨i,eq⟩|eq)|⟨z,eq⟩)
    · exact apart i 0 eq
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
end Erdos556External.Even20Q3NoFansCut6
