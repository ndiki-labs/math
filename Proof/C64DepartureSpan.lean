module
import all Erdos556External.EvenAdaptiveDepartures
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Private Erdős #556 collaboration under Christian Hissibini.
Translation by 8 inside a block of 17 gives a disjoint copy of a
family with no usable pair. -/
namespace Erdos556External.C64DepartureSpan

open Finset
open scoped Classical BigOperators
set_option autoImplicit false

def blockCapacity (p : Nat) : Nat :=
  8*(p/17)+min 8 (p%17+1)

def Enough (p u d : Nat) : Prop :=
  EvenDepartureSpan.Enough p u d ∨ (9≤u ∧ blockCapacity p<d)

instance (p u d : Nat) : Decidable (Enough p u d) := by
  unfold Enough
  infer_instance

private def turn (i : Fin 17) : Fin 17 :=
  ⟨(i.val+8)%17, Nat.mod_lt _ (by decide)⟩

private theorem turn_injective : Function.Injective turn := by
  intro x y eq
  have same := congrArg Fin.val eq
  change (x.val+8)%17=(y.val+8)%17 at same
  exact Fin.ext (by have := x.isLt; have := y.isLt; omega)

private theorem block_bound (S : Finset (Fin 17))
    (separate : ∀ i∈S,∀ j∈S,¬(i.val+8=j.val ∨ j.val+9=i.val)) :
    S.card≤8 := by
  have disjoint : Disjoint S (S.image turn) := by
    apply disjoint_left.mpr
    intro x inS rotated
    obtain ⟨y,hy,eq⟩ := mem_image.mp rotated
    have same := congrArg Fin.val eq
    change (y.val+8)%17=x.val at same
    have posY := y.isLt
    have posX := x.isLt
    exact separate y hy x inS (by omega)
  have count := card_union_of_disjoint disjoint
  have bound := card_le_univ (S ∪ S.image turn)
  rw [card_image_of_injective _ turn_injective] at count
  rw [Fintype.card_fin,count] at bound
  omega

theorem select {p u d : Nat} (positive : 1≤d) (wide : 8≤u)
    (enough : Enough p u d) (f : Fin d → Fin (p+1)) (injective : Function.Injective f) :
    ∃ i j, (f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+u := by
  classical
  rcases enough with old | ⟨width,count⟩
  · exact EvenAdaptiveDepartures.select positive wide old f injective
  by_contra absent
  let index (i : Fin d) := (f i).val/17
  let group (k : Nat) : Finset (Fin d) := univ.filter (fun i=>index i=k)
  let residue (i : Fin d) : Fin 17 := ⟨(f i).val%17,Nat.mod_lt _ (by decide)⟩
  have code {k : Nat} (i j : Fin d) (hi : i∈group k) (hj : j∈group k)
      (same : residue i = residue j) : i=j := by
    have iBlock := (mem_filter.mp hi).2
    have jBlock := (mem_filter.mp hj).2
    change (f i).val/17=k at iBlock
    change (f j).val/17=k at jBlock
    have remainders := congrArg Fin.val same
    change (f i).val%17=(f j).val%17 at remainders
    exact injective (Fin.ext (by omega))
  have cap (k : Nat) : (group k).card≤8 := by
    have limited := block_bound ((group k).image residue) (by
      intro x hx y hy clash
      obtain ⟨i,hi,ex⟩ := mem_image.mp hx
      obtain ⟨j,hj,ey⟩ := mem_image.mp hy
      have iBlock := (mem_filter.mp hi).2
      have jBlock := (mem_filter.mp hj).2
      change (f i).val/17=k at iBlock
      change (f j).val/17=k at jBlock
      have tx := congrArg Fin.val ex
      have ty := congrArg Fin.val ey
      change (f i).val%17=x.val at tx
      change (f j).val%17=y.val at ty
      rcases clash with forward | backward
      · exact absent ⟨i,j,by omega,by omega⟩
      · exact absent ⟨j,i,by omega,by omega⟩)
    rw [card_image_of_injOn (fun i hi j hj same=>code i j hi hj same)] at limited
    exact limited
  have lastCap : (group (p/17)).card≤p%17+1 := by
    let encode (i : group (p/17)) : Fin (p%17+1) :=
      ⟨(residue i.val).val,by
        have iBlock := (mem_filter.mp i.property).2
        have fits := (f i.val).isLt
        change (f i.val).val/17=p/17 at iBlock
        change (f i.val).val%17<p%17+1
        omega⟩
    have inj : Function.Injective encode := by
      intro i j same
      have vals := congrArg (fun x : Fin (p%17+1) => x.val) same
      exact Subtype.ext (code i.val j.val i.property j.property (Fin.ext vals))
    have bound := Fintype.card_le_of_injective encode inj
    simpa only [Fintype.card_coe,Fintype.card_fin] using bound
  have into : Set.MapsTo index (↑(univ : Finset (Fin d))) (↑(Finset.range (p/17+1))) := by
    intro i _
    have fits := (f i).isLt
    apply Finset.mem_range.mpr
    change (f i).val/17<p/17+1
    omega
  have sum := card_eq_sum_card_fiberwise into
  change (univ : Finset (Fin d)).card=∑ k∈Finset.range (p/17+1),(group k).card at sum
  rw [card_univ,Fintype.card_fin,Finset.sum_range_succ] at sum
  have other : (∑ k∈Finset.range (p/17),(group k).card)≤8*(p/17) := by
    have estimate := Finset.sum_le_sum (s := Finset.range (p/17)) (fun k _=>cap k)
    simpa only [Finset.sum_const_nat (fun _ _=>rfl),Finset.card_range,Nat.mul_comm] using estimate
  unfold blockCapacity at count
  have endCap : (group (p/17)).card≤min 8 (p%17+1) := Nat.le_min.mpr ⟨cap _,lastCap⟩
  omega

#print axioms select

end Erdos556External.C64DepartureSpan
