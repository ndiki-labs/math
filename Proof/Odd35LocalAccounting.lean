module
public meta import Lean.PrivateName
import all Odd35FiveLineCharge

namespace Erdos556External.Odd35LocalAccounting
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem incidence {Z : Type u} [Fintype Z] {k : Nat} (line : Fin k→Z→Prop)
    (b c : Z) (different : b≠c)
    (separate : ∀ i j : Fin k,i≠j → ∀ z : Z,z≠b → z≠c → line i z → line j z → False) :
    (∑ i : Fin k,Fintype.card {z : Z // line i z})+2 ≤
      Fintype.card Z+Fintype.card {i : Fin k // line i b}+Fintype.card {i : Fin k // line i c} := by
  classical
  let Free := {z : Z // z≠b ∧ z≠c}
  let B := {i : Fin k // line i b}
  let C := {i : Fin k // line i c}
  let project (x : Σ i : Fin k,{z : Z // line i z}) : Free ⊕ (B⊕C) :=
    if hb : x.2.val=b then Sum.inr (.inl ⟨x.1,hb ▸ x.2.property⟩)
    else if hc : x.2.val=c then Sum.inr (.inr ⟨x.1,hc ▸ x.2.property⟩)
    else Sum.inl ⟨x.2.val,hb,hc⟩
  have once : Function.Injective project := by
    rintro ⟨i,x⟩ ⟨j,y⟩ equal
    by_cases xb : x.val=b <;> by_cases yb : y.val=b
    · simp [project,xb,yb] at equal
      have ij : i=j := congrArg (fun t : B=>t.val) equal
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext (xb.trans yb.symm))
    · by_cases yc : y.val=c <;> simp [project,xb,yb,yc,different.symm] at equal
    · by_cases xc : x.val=c <;> simp [project,xb,yb,xc,different.symm] at equal
    by_cases xc : x.val=c <;> by_cases yc : y.val=c
    · simp [project,xb,yb,xc,yc,different.symm] at equal
      have ij : i=j := congrArg (fun t : C=>t.val) equal
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext (xc.trans yc.symm))
    · simp [project,xb,yb,xc,yc,different.symm] at equal
    · simp [project,xb,yb,xc,yc,different.symm] at equal
    simp [project,xb,yb,xc,yc] at equal
    have same : x.val=y.val := congrArg (fun t : Free=>t.val) equal
    have ij : i=j := Classical.byContradiction fun ne=>
      separate i j ne x.val xb xc x.property (same.symm ▸ y.property)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext same)
  have bound := Fintype.card_le_of_injective project once
  rw [Fintype.card_sigma,Fintype.card_sum,Fintype.card_sum] at bound
  let pack (x : Free ⊕ Fin 2) : Z := Sum.elim Subtype.val (fun i=>if i=0 then b else c) x
  have packed : Function.Injective pack := by
    have cases (i : Fin 2) : i=0 ∨ i=1 := by omega
    intro x y equal
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext equal)
      | inr y =>
        rcases cases y with rfl|rfl
        · exact (x.property.1 equal).elim
        exact (x.property.2 equal).elim
    | inr x =>
      cases y with
      | inl y =>
        rcases cases x with rfl|rfl
        · exact (y.property.1 equal.symm).elim
        exact (y.property.2 equal.symm).elim
      | inr y =>
        rcases cases x with rfl|rfl <;> rcases cases y with rfl|rfl
        · rfl
        · exact (different equal).elim
        · exact (different equal.symm).elim
        rfl
  have packedCard := Fintype.card_le_of_injective pack packed
  rw [Fintype.card_sum,Fintype.card_fin] at packedCard
  change (∑ i,Fintype.card {z : Z // line i z}) ≤ Fintype.card Free+(Fintype.card B+Fintype.card C) at bound
  change _+2 ≤ _+Fintype.card B+Fintype.card C
  omega

macro "localBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem pathBudget {V : Type u} [Fintype V] {p k n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (S : Path G.Adj (n+1)) (apart : ∀ i j,P.vertex i≠S.vertex j)
    (standard : ¬Extends P) (embed : Fin k→Fin (n+1)) (once : Function.Injective embed) :
    (∑ i,contacts P (S.vertex (embed i)))≤p+n+1 := by
  have all := contacts_total G P S apart standard
  rw [←Finset.sum_image (s:=(Finset.univ : Finset (Fin k))) (f:=fun j=>contacts P (S.vertex j)) once.injOn]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans all

theorem charge {V : Type u} [Fintype V] {p q δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (rows : Fin k→Outside P) (b c : Exterior P Q apart) (different : b≠c)
    (separate : ∀ i j : Fin k,i≠j→∀ z : Exterior P Q apart,z≠b→z≠c→
      G.Adj (rows i).val z.val.val→G.Adj (rows j).val z.val.val→False) :
    k*δ+2 ≤
      (∑ i,contacts P (rows i).val)+(∑ i,contacts Q (rows i).val)+Fintype.card (Exterior P Q apart)+
        Fintype.card {i : Fin k // G.Adj (rows i).val b.val.val}+
        Fintype.card {i : Fin k // G.Adj (rows i).val c.val.val} := by
  classical
  let Z := Exterior P Q apart
  let line (i : Fin k) (z : Z) := G.Adj (rows i).val z.val.val
  let count (i : Fin k) := Fintype.card {z : Z // line i z}
  have outer := incidence line b c different separate
  have one (i : Fin k) : δ≤contacts P (rows i).val+contacts Q (rows i).val+count i := by
    have pay := minimum (rows i).val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart (rows i),
      exterior_rows G P Q apart (fun _=>rows i) 0] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin k))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  change (∑ i,count i)+2≤Fintype.card Z+Fintype.card {i // line i b}+Fintype.card {i // line i c} at outer
  change k*δ+2≤_+_+Fintype.card Z+Fintype.card {i // line i b}+Fintype.card {i // line i c}
  omega

#print axioms charge
end Erdos556External.Odd35LocalAccounting
