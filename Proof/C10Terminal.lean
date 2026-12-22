module
import all C30ExteriorRecruit
import all C30BlockSupport

/-! A smallest subset with at most one boundary vertex has no cut vertex.
Every other vertex retains all its neighbours. -/
namespace Erdos556External.C10Terminal
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem avoid {V : Type u} (A B : Finset V) (lt : B.card<A.card) : ∃ x∈A,x∉B := by
  by_contra! none
  exact (Nat.not_lt_of_le (Finset.card_le_card (show A⊆B from fun x hx=>none x hx))) lt

private def Closed {V : Type u} (H : SimpleGraph V) (A : Finset V) : Prop :=
  2≤A.card ∧ ∃ c : V,∀ x∈A,x≠c→∀ y,H.Adj x y→y∈A

theorem terminal {V : Type u} [Fintype V] [Nonempty V] (H : SimpleGraph V)
    (minimum : ∀ v,3≤degree H.Adj v) :
    ∃ A : Finset V,4≤A.card ∧
      (∃ c : V,∀ x∈A,x≠c→∀ y,H.Adj x y→y∈A) ∧
      (∀ S : Set ↥A,S.ncard<2→ ((H.induce (A : Set V)).induce Sᶜ).Connected) := by
  classical
  let v : V := Classical.arbitrary V
  have size : 3≤Fintype.card V :=
    (minimum v).trans (Fintype.card_le_of_injective
      (fun z : {y : V // H.Adj v y}=>z.val) Subtype.val_injective)
  let pool := (Finset.univ : Finset (Finset V)).filter (Closed H)
  have mem (A : Finset V) : A∈pool ↔ Closed H A := by simp [pool]
  have nonempty : pool.Nonempty := by
    refine ⟨Finset.univ,(mem _).mpr ⟨?_,v,fun x _ _ y _=>Finset.mem_univ _⟩⟩
    rw [Finset.card_univ]
    omega
  obtain ⟨A,inPool,least⟩ := Finset.exists_min_image pool Finset.card nonempty
  obtain ⟨two,c,closed⟩ := (mem A).mp inPool
  have large : 4≤A.card := by
    obtain ⟨x,hx,xc⟩ := avoid A {c} (by simp <;> omega)
    have covers (y) (edge : H.Adj x y) : y∈A.erase x :=
      Finset.mem_erase.mpr ⟨(H.ne_of_adj edge).symm,closed x hx (by simpa using xc) y edge⟩
    let emit (y : {y // H.Adj x y}) : ↥(A.erase x) := ⟨y.val,covers _ y.property⟩
    have bound := (minimum x).trans (Fintype.card_le_of_injective emit
      (fun _ _ eq=>Subtype.ext (congrArg (fun z : ↥(A.erase x)=>z.val) eq)))
    rw [Fintype.card_coe,Finset.card_erase_of_mem hx] at bound
    omega
  refine ⟨A,large,⟨c,closed⟩,?_⟩
  intro S small
  let K := H.induce (A : Set V)
  let T : Set ↥A := Sᶜ
  let L := K.induce T
  obtain ⟨d,excluded⟩ : ∃ d : V,∀ z∈S,z.val=d := by
    by_cases occupied : S.Nonempty
    · obtain ⟨d,hd⟩ := occupied
      refine ⟨d.val,?_⟩
      intro z hz
      by_contra different
      have ne : z≠d := fun e=>different (congrArg Subtype.val e)
      have subset : ({z,d} : Set ↥A)⊆S := by
        intro t member
        rcases (show t=z ∨ t=d by simpa using member) with rfl|rfl
        · exact hz
        exact hd
      have bound := Set.ncard_le_ncard subset (Set.toFinite _)
      rw [Set.ncard_pair ne] at bound
      omega
    exact ⟨v,fun z hz=>(occupied ⟨z,hz⟩).elim⟩
  have surviving : Nonempty ↥T := by
    obtain ⟨x,hx,xd⟩ := avoid A {d} (by simp <;> omega)
    refine ⟨⟨⟨x,hx⟩,?_⟩⟩
    exact fun hxS=>xd (Finset.mem_singleton.mpr (excluded _ hxS))
  refine {preconnected:=?_,nonempty:=surviving}
  intro a b
  change L.Reachable a b
  by_contra missing
  obtain ⟨x,y,separate,away⟩ :
      ∃ x y : ↥T,¬L.Reachable x y ∧ ∀ z : ↥T,L.Reachable x z→z.val.val≠c := by
    by_cases left : ∀ z : ↥T,L.Reachable a z→z.val.val≠c
    · exact ⟨a,b,missing,left⟩
    push Not at left
    obtain ⟨z,reach,zc⟩ := left
    refine ⟨b,a,fun h=>missing h.symm,?_⟩
    intro t bt tc
    have same : z=t := Subtype.ext (Subtype.ext (zc.trans tc.symm))
    subst t
    exact missing (reach.trans bt.symm)
  let D := A.filter fun z=> (∃ w : ↥A,w∈S ∧ w.val=z) ∨
    (∃ w : ↥T,L.Reachable x w ∧ w.val.val=z)
  have belongs (z : ↥T) (h : L.Reachable x z) : z.val.val∈D :=
    Finset.mem_filter.mpr ⟨z.val.property,Or.inr ⟨z,h,rfl⟩⟩
  have outside : y.val.val∉D := by
    intro h
    rcases (Finset.mem_filter.mp h).2 with ⟨w,deleted,eq⟩|⟨w,reach,eq⟩
    · have same : w=y.val := Subtype.ext eq
      exact y.property (same ▸ deleted)
    have same : w=y := Subtype.ext (Subtype.ext eq)
    exact separate (same ▸ reach)
  have strict : D.card<A.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,?_⟩
    intro eq
    exact outside (eq.symm ▸ y.val.property)
  have captures (z : ↥T) (h : L.Reachable x z) (r : V) (e : H.Adj z.val.val r) : r∈D := by
    have hr := closed z.val.val z.val.property (away _ h) r e
    let t : ↥A := ⟨r,hr⟩
    by_cases deleted : t∈S
    · exact Finset.mem_filter.mpr ⟨hr,Or.inl ⟨t,deleted,rfl⟩⟩
    let w : ↥T := ⟨t,deleted⟩
    exact belongs w (h.trans (show L.Adj z w from e).reachable)
  have root : L.Reachable x x := ⟨Walk.nil⟩
  have enough : 2≤D.card := by
    let emit (r : {r // H.Adj x.val.val r}) : ↥D := ⟨r.val,captures _ root _ r.property⟩
    have bound := (minimum x.val.val).trans (Fintype.card_le_of_injective emit
      (fun _ _ eq=>Subtype.ext (congrArg (fun z : ↥D=>z.val) eq)))
    rw [Fintype.card_coe] at bound
    omega
  have smaller : Closed H D := by
    refine ⟨enough,d,?_⟩
    intro z hz zd r e
    rcases (Finset.mem_filter.mp hz).2 with ⟨w,deleted,eq⟩|⟨w,reach,eq⟩
    · exact (zd (eq.symm.trans (excluded w deleted))).elim
    subst z
    exact captures w reach r e
  exact (Nat.not_lt_of_le (least D ((mem D).mpr smaller))) strict

#print axioms terminal
end Erdos556External.C10Terminal
