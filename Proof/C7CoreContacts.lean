module
import all C7CoreSides
namespace Erdos556External.C7CoreContacts
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides
open C7OrderFourteenMinimum (degree)
open C7DenseBipartiteFivePaths (defects defect)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

variable {m : Nat} {G : Graph m} {A B : Finset (Fin m)} {x y : Fin m}
@[simp] theorem member : y∈contacts G B x ↔ y∈B ∧ G.Adj x y := Finset.mem_filter

theorem small_common (s : Shore G A B) (eq : m=12) (hx : x∈A) (hy : y∈A) :
    3≤(contacts G B x ∩ contacts G B y).card := by
  let U := contacts G B x ∩ contacts G B y
  let D := B \ U
  let f (z : Fin m) := (if G.Adj x z then y else x,z)
  have sub : D.image f ⊆ defects G A B := by
    intro p h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨bz,away⟩ := Finset.mem_sdiff.mp hz
    by_cases adj : G.Adj x z
    · have miss : ¬G.Adj y z := fun link=>away (Finset.mem_inter.mpr
        ⟨member.mpr ⟨bz,adj⟩,member.mpr ⟨bz,link⟩⟩)
      simp only [f,ite_eq_left adj]
      exact (defect G A B y z).mpr ⟨hy,bz,miss⟩
    simp only [f,ite_eq_right adj]
    exact (defect G A B x z).mpr ⟨hx,bz,adj⟩
  have price := Finset.card_le_card sub
  have once : Function.Injective f := fun _ _ e=>congrArg Prod.snd e
  rw [Finset.card_image_of_injective _ once] at price
  have hi := (small_order s eq).2.2
  have small : U ⊆ B := fun _ hu=>(member.mp (Finset.mem_inter.mp hu).1).1
  have sum : D.card+U.card=B.card := Finset.card_sdiff_add_card_eq_card small
  change 3≤U.card
  omega

theorem enough (s : Shore G A B) (hx : x∈A) : 3≤(contacts G B x).card := by
  by_cases eq : m=12
  · simpa using small_common s eq hx hx
  rw [degree_contacts s hx]
  have h := s.high x
  have := s.size
  unfold cutoff at h
  split_ifs at h <;> omega

theorem major (s : Shore G A B) (gt : 13≤m) (small : A.card≤11) :
    5≤cutoff m ∧ A.card<2*cutoff m := by
  have := minSide (flip s)
  have := sizes s
  unfold cutoff at *
  split_ifs at * <;> omega

theorem overlap (s : Shore G A B) (small : B.card≤11) (hx : x∈A) (hy : y∈A) :
    ∃ z,z∈B ∧ G.Adj x z ∧ G.Adj y z := by
  have nonempty : 0<(contacts G B x ∩ contacts G B y).card := by
    by_cases eq : m=12
    · have := small_common s eq hx hy
      omega
    have size := s.size
    have bound := (major (flip s) (by omega) small).2
    have cost := Finset.card_union_add_card_inter (contacts G B x) (contacts G B y)
    have part : contacts G B x ∪ contacts G B y ⊆ B :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have cap := Finset.card_le_card part
    rw [degree_contacts s hx,degree_contacts s hy] at cost
    have := s.high x
    have := s.high y
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp nonempty
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hz
  exact ⟨z,(member.mp a).1,(member.mp a).2,(member.mp b).2⟩

theorem fresh {U D : Finset (Fin m)} (large : D.card<U.card) : ∃ z,z∈U ∧ z∉D := by
  by_contra! miss
  have sub : U ⊆ D := fun z hz=>miss z hz
  exact Nat.not_le.mpr large (Finset.card_le_card sub)

theorem card_pair (x y : Fin m) : ({x,y} : Finset (Fin m)).card≤2 := by
  have a := Finset.card_insert_le x ({y} : Finset (Fin m))
  rw [Finset.card_singleton] at a
  exact a

theorem pick_pair {U V : Finset (Fin m)} (large : 3≤U.card) (other : 3≤V.card) (w : Fin m) :
    ∃ b c,b∈U ∧ c∈V ∧ b≠w ∧ c≠w ∧ b≠c := by
  obtain ⟨b,hb,nb⟩ := fresh (D:={w}) (U:=U) (by rw [Finset.card_singleton];omega)
  obtain ⟨c,hc,nc⟩ := fresh (D:={w,b}) (U:=V) (by have := card_pair w b;omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nb nc
  exact ⟨b,c,hb,hc,nb,nc.1,fun e=>nc.2 e.symm⟩

#print axioms overlap
end Erdos556External.C7CoreContacts
