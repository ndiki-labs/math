module
import all Erdos556External.TailWindowReserve

/-! Private #556, Christian Hissibini. Four prescribed B anchors are
recruited in the opposite real side. They are removed from the U pool
before completion. Their inclusion costs no extra four local vertices.
No disjointness between B and U within a side is postulated. -/
namespace Erdos556External.WeightedWindowReserve
open Erdos556 DistinctRepresentatives
set_option autoImplicit false

theorem reserve_four_B {V : Type} {b0 b r : Nat} (side : Bool)
    (five : 5≤r) (four : 4≤b0) (room : r≤2*b)
    (supports : Bool → List V) (distinct : (supports false++supports true).Nodup)
    (B : Bool → Fin b0 → V) (U : Bool → Fin b → V)
    (bi : ∀ side,Function.Injective (B side)) (ui : ∀ side,Function.Injective (U side))
    (bInside : ∀ side i,B side i∈supports side) (uInside : ∀ side i,U side i∈supports side) :
    ∃ nearby : List V,nearby.Nodup ∧ nearby.length≤r-b ∧ nearby ⊆ supports side ∧
      ∃ A : Fin r → V,Function.Injective A ∧
        (∀ i,A i∈supports (!side) ∨ A i∈nearby) ∧
        (∀ i,(∃ j,A i=B (!side) j) ∨ (∃ s j,A i=U s j)) ∧
        (∀ i,i.val<3 ∨ i.val+1=r → ∃ j,A i=B (!side) j) := by
  classical
  let forced := (List.ofFn (B (!side))).take 4
  have forceDistinct : forced.Nodup := (List.nodup_ofFn.mpr (bi (!side))).take
  have forceLen : forced.length=4 := by simp [forced];omega
  have getMember {k : Nat} (labels : Fin k → V) {x : V} (hx : x∈List.ofFn labels) : ∃ i,x=labels i := by
    obtain ⟨i,same⟩ := List.mem_ofFn.mp hx
    exact ⟨i,same.symm⟩
  have forceIn : ∀ x∈forced,∃ j,x=B (!side) j := by
    intro x hx
    exact getMember _ (List.mem_of_mem_take hx)
  have forceSide : forced ⊆ supports (!side) := by
    intro x hx
    obtain ⟨j,same⟩ := forceIn x hx
    rw [same]
    exact bInside (!side) j
  have sidesApart : ∀ s,∀ x∈supports s,∀ y∈supports (!s),x≠y := by
    intro s x hx y hy equal
    cases s
    · exact (List.nodup_append.mp distinct).2.2 x hx y hy equal
    · exact (List.nodup_append.mp distinct).2.2 y hy x hx equal.symm
  let O := available (List.ofFn (U (!side))) forced
  have oDistinct : O.Nodup := (List.nodup_ofFn.mpr (ui (!side))).filter _
  have oBudget : b≤O.length+4 := by
    have budget := available_budget (List.ofFn (U (!side))) forced (List.nodup_ofFn.mpr (ui (!side)))
    change (List.ofFn (U (!side))).length≤O.length+forced.length at budget
    simpa only [List.length_ofFn,forceLen] using budget
  let opposite := O.take (r-4)
  let nearby := (List.ofFn (U side)).take ((r-4)-O.length)
  let ordinary := opposite++nearby
  have nearLen : nearby.length=(r-4)-O.length := by
    simp only [nearby,List.length_take,List.length_ofFn]
    omega
  have oppLen : opposite.length=min (r-4) O.length := by simp [opposite]
  have ordinaryLen : ordinary.length=r-4 := by
    simp only [ordinary,List.length_append,oppLen,nearLen]
    omega
  have nearCost : nearby.length≤r-b := by rw [nearLen];omega
  have nearDistinct : nearby.Nodup := (List.nodup_ofFn.mpr (ui side)).take
  have oppU : ∀ x∈opposite,∃ j,x=U (!side) j := by
    intro x hx
    have member := ((mem_available x _ _).mp (List.mem_of_mem_take hx)).1
    exact getMember _ member
  have nearU : ∀ x∈nearby,∃ j,x=U side j := by
    intro x hx
    exact getMember _ (List.mem_of_mem_take hx)
  have oppSide : opposite ⊆ supports (!side) := by
    intro x hx
    obtain ⟨j,same⟩ := oppU x hx
    rw [same];exact uInside (!side) j
  have nearSide : nearby ⊆ supports side := by
    intro x hx
    obtain ⟨j,same⟩ := nearU x hx
    rw [same];exact uInside side j
  have ordinaryDistinct : ordinary.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨oDistinct.take,nearDistinct,?_⟩
    intro x hx y hy equal
    exact sidesApart side y (nearSide hy) x (oppSide hx) equal.symm
  have baseDistinct : (forced++ordinary).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨forceDistinct,ordinaryDistinct,?_⟩
    intro x hx y hy equal
    rcases List.mem_append.mp hy with oppositeIn | nearIn
    · have away := ((mem_available y _ _).mp (List.mem_of_mem_take oppositeIn)).2
      exact away (equal ▸ hx)
    · exact sidesApart side y (nearSide nearIn) x (forceSide hx) equal.symm
  let front := forced.take 3
  let suffix := forced.drop 3
  let ordered := (front++ordinary)++suffix
  have prefLen : front.length=3 := by simp [front,forceLen]
  have suffixLen : suffix.length=1 := by simp [suffix,forceLen]
  have join : front++suffix=forced := List.take_append_drop 3 forced
  have comm : (ordinary++suffix).Perm (suffix++ordinary) := List.perm_append_comm
  have perm0 := List.Perm.append_left front comm
  have rhs : front++(suffix++ordinary)=forced++ordinary := by rw [←List.append_assoc,join]
  rw [rhs] at perm0
  have perm : ordered.Perm (forced++ordinary) := by simpa only [ordered,List.append_assoc] using perm0
  have orderedDistinct : ordered.Nodup := perm.nodup_iff.mpr baseDistinct
  have orderedLen : ordered.length=r := by
    simp only [ordered,List.length_append,prefLen,ordinaryLen,suffixLen]
    omega
  let A := fun i : Fin r => ordered[i.val]'(by rw [orderedLen];exact i.isLt)
  have ai : Function.Injective A := by
    intro i j same
    exact Fin.ext (orderedDistinct.eq_of_getElem_eq (by rw [orderedLen];exact i.isLt) (by rw [orderedLen];exact j.isLt) same)
  have aMember : ∀ i,A i∈forced++ordinary := fun i => perm.mem_iff.mp (List.getElem_mem _)
  refine ⟨nearby,nearDistinct,nearCost,nearSide,A,ai,?_,?_,?_⟩
  · intro i
    rcases List.mem_append.mp (aMember i) with f | o
    · exact Or.inl (forceSide f)
    · rcases List.mem_append.mp o with opp | near
      · exact Or.inl (oppSide opp)
      · exact Or.inr near
  · intro i
    rcases List.mem_append.mp (aMember i) with f | o
    · exact Or.inl (forceIn _ f)
    · rcases List.mem_append.mp o with opp | near
      · obtain ⟨j,same⟩ := oppU _ opp
        exact Or.inr ⟨!side,j,same⟩
      · obtain ⟨j,same⟩ := nearU _ near
        exact Or.inr ⟨side,j,same⟩
  · intro i special
    have inForce : A i∈forced := by
      rcases special with early | last
      · have firstBound : i.val<(front++ordinary).length := by simp only [List.length_append,prefLen];omega
        have prefBound : i.val<front.length := by rw [prefLen];omega
        have value : A i=front[i.val]'prefBound := by
          change ((front++ordinary)++suffix)[i.val]'(by change i.val<ordered.length;rw [orderedLen];exact i.isLt)=_
          rw [List.getElem_append_left firstBound,List.getElem_append_left prefBound]
        rw [value]
        exact List.mem_of_mem_take (List.getElem_mem _)
      · have after : (front++ordinary).length≤i.val := by
          simp only [List.length_append,prefLen,ordinaryLen]
          omega
        have offset : i.val-(front++ordinary).length=0 := by
          simp only [List.length_append,prefLen,ordinaryLen]
          omega
        have value : A i=suffix[0]'(by rw [suffixLen];omega) := by
          change ((front++ordinary)++suffix)[i.val]'(by change i.val<ordered.length;rw [orderedLen];exact i.isLt)=_
          rw [List.getElem_append_right after]
          simp only [offset]
        rw [value]
        exact List.mem_of_mem_drop (List.getElem_mem _)
    exact forceIn _ inForce

#print axioms Erdos556External.WeightedWindowReserve.reserve_four_B
end Erdos556External.WeightedWindowReserve
