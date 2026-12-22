module
import all Odd35LocalAccounting

namespace Erdos556External.Odd33TaggedAccounting
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem incidence {Z : Type u} [Fintype Z] {k t : Nat} (line : Fin k→Z→Prop)
    (tag : Fin t→Z) (once : Function.Injective tag)
    (separate : ∀ i j : Fin k,i≠j → ∀ z : Z,(∀ a,z≠tag a) → line i z → line j z → False) :
    (∑ i : Fin k,Fintype.card {z : Z // line i z})+t ≤
      Fintype.card Z+(∑ a : Fin t,Fintype.card {i : Fin k // line i (tag a)}) := by
  classical
  let Free := {z : Z // ∀ a,z≠tag a}
  let Tagged := Σ a : Fin t,{i : Fin k // line i (tag a)}
  let project (x : Σ i : Fin k,{z : Z // line i z}) : Free ⊕ Tagged :=
    if h : ∃ a,x.2.val=tag a then
      .inr ⟨Classical.choose h,⟨x.1,Classical.choose_spec h ▸ x.2.property⟩⟩
    else .inl ⟨x.2.val,fun a eq=>h ⟨a,eq⟩⟩
  have onceProject : Function.Injective project := by
    rintro ⟨i,x⟩ ⟨j,y⟩ equal
    by_cases hx : ∃ a,x.val=tag a <;> by_cases hy : ∃ a,y.val=tag a
    · simp only [project,dite_eq_left hx,dite_eq_left hy,Sum.inr.injEq] at equal
      have tags := congrArg (fun a : Tagged=>a.1) equal
      have rows : i=j := congrArg (fun a : Tagged=>a.2.val) equal
      have same := (Classical.choose_spec hx).trans ((congrArg tag tags).trans (Classical.choose_spec hy).symm)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext same)
    · simp [project,hx,hy] at equal
    · simp [project,hx,hy] at equal
    simp only [project,dite_eq_right hx,dite_eq_right hy,Sum.inl.injEq] at equal
    have same := congrArg (fun a : Free=>a.val) equal
    have ij : i=j := Classical.byContradiction fun ne=>
      separate i j ne x.val (fun a eq=>hx ⟨a,eq⟩) x.property (same.symm ▸ y.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext same)
  have bound := Fintype.card_le_of_injective project onceProject
  rw [Fintype.card_sigma,Fintype.card_sum] at bound
  have sizeTag : Fintype.card Tagged=∑ a : Fin t,Fintype.card {i : Fin k // line i (tag a)} :=
    Fintype.card_sigma
  rw [sizeTag] at bound
  let pack : Free ⊕ Fin t → Z := Sum.elim Subtype.val tag
  have packed : Function.Injective pack := by
    intro x y equal
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext equal)
      | inr y => exact (x.property y equal).elim
    | inr x =>
      cases y with
      | inl y => exact (y.property x equal.symm).elim
      | inr y => exact congrArg Sum.inr (once equal)
  have packedCard := Fintype.card_le_of_injective pack packed
  rw [Fintype.card_sum,Fintype.card_fin] at packedCard
  omega

theorem charge {V : Type u} [Fintype V] {p q δ k t : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (rows : Fin k→Outside P) (tag : Fin t→Exterior P Q apart) (once : Function.Injective tag)
    (separate : ∀ i j : Fin k,i≠j→∀ z : Exterior P Q apart,(∀ a,z≠tag a)→
      G.Adj (rows i).val z.val.val→G.Adj (rows j).val z.val.val→False) :
    k*δ+t ≤
      (∑ i,contacts P (rows i).val)+(∑ i,contacts Q (rows i).val)+Fintype.card (Exterior P Q apart)+
        (∑ a : Fin t,Fintype.card {i : Fin k // G.Adj (rows i).val (tag a).val.val}) := by
  classical
  let Z := Exterior P Q apart
  let line (i : Fin k) (z : Z) := G.Adj (rows i).val z.val.val
  let count (i : Fin k) := Fintype.card {z : Z // line i z}
  have outer := incidence line tag once separate
  have one (i : Fin k) : δ≤contacts P (rows i).val+contacts Q (rows i).val+count i := by
    have pay := minimum (rows i).val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart (rows i),
      exterior_rows G P Q apart (fun _=>rows i) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  change (∑ i,count i)+t≤Fintype.card Z+(∑ a : Fin t,Fintype.card {i // line i (tag a)}) at outer
  change k*δ+t≤_+_+Fintype.card Z+(∑ a : Fin t,Fintype.card {i // line i (tag a)})
  omega

#print axioms charge
end Erdos556External.Odd33TaggedAccounting
