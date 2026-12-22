module
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.C16SparseTally
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def pair {k : Nat} (i j : Fin k) : Fin k×Fin k := if i<j then (i,j) else (j,i)

private theorem pair_sum {k : Nat} (i j : Fin k) : (pair i j).1.val+(pair i j).2.val=i.val+j.val := by
  unfold pair
  split_ifs <;> simp [Nat.add_comm]

private theorem pair_lt {k : Nat} (i j : Fin k) (different : i≠j) : (pair i j).1<(pair i j).2 := by
  unfold pair
  split_ifs with same
  · exact same
  exact lt_of_le_of_ne (le_of_not_gt same) different.symm

theorem score {Z : Type u} [Fintype Z] {k : Nat}
    (line : Fin k→Z→Prop) (active : Z→Prop) (keep : Fin k×Fin k→Bool)
    (used : ∀ i z,line i z → active z)
    (key : Z→Fin k) (chosen : ∀ i z,line i z → line (key z) z)
    (permitted : ∀ i z,line i z → i≠key z → keep (pair i (key z))=true)
    (noRepeat : ∀ (i j : Fin k), i<j → keep (i,j)=true → ∀ z w : Z,
      line i z → line j z → line i w → line j w → z=w) :
    (∑ i : Fin k,Fintype.card {z : Z // line i z})≤Fintype.card {z : Z // active z}+
      Fintype.card {a : Fin k×Fin k // a.1<a.2 ∧ keep a=true} := by
  classical
  have both (i j : Fin k) (z : Z) (a : line i z) (b : line j z) :
      line (pair i j).1 z ∧ line (pair i j).2 z := by
    unfold pair
    split_ifs
    · exact ⟨a,b⟩
    exact ⟨b,a⟩
  let project (x : Σ i : Fin k,{z : Z // line i z}) : {z : Z // active z} ⊕ {a : Fin k×Fin k // a.1<a.2 ∧ keep a=true} :=
    if same : x.1=key x.2.val then Sum.inl ⟨x.2.val,used _ _ x.2.property⟩
    else Sum.inr ⟨pair x.1 (key x.2.val),pair_lt _ _ same,permitted _ _ x.2.property same⟩
  have injective : Function.Injective project := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    by_cases ix : i=key x.val
    · by_cases jy : j=key y.val
      · simp only [project,ix,jy,dite_eq_left,Sum.inl.injEq] at eq
        have val : x.val=y.val := congrArg Subtype.val eq
        have same := ix.trans ((congrArg key val).trans jy.symm)
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext val)
      simp [project,ix,jy] at eq
    by_cases jy : j=key y.val
    · simp [project,ix,jy] at eq
    let unpack : {z : Z // active z} ⊕ {a : Fin k×Fin k // a.1<a.2 ∧ keep a=true} → Option (Fin k×Fin k) :=
      Sum.elim (fun _=>none) (fun entry=>some entry.val)
    have decoded := congrArg unpack eq
    have pairEq : pair i (key x.val)=pair j (key y.val) := by
      simpa only [project,dite_eq_right ix,dite_eq_right jy,unpack,Sum.elim_inr,Option.some.injEq] using decoded
    have linksX := both i (key x.val) x.val x.property (chosen _ _ x.property)
    have linksY := both j (key y.val) y.val y.property (chosen _ _ y.property)
    rw [←pairEq] at linksY
    have same : x.val=y.val := noRepeat _ _ (pair_lt _ _ ix)
      (permitted _ _ x.property ix) x.val y.val linksX.1 linksX.2 linksY.1 linksY.2
    have compare := congrArg (fun ij : Fin k×Fin k=>ij.1.val+ij.2.val) pairEq
    rw [pair_sum,pair_sum,same] at compare
    have ij : i=j := Fin.ext (by omega)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext same)
  have bound := Fintype.card_le_of_injective project injective
  simpa only [Fintype.card_sigma,Fintype.card_sum] using bound

#print axioms score
end Erdos556External.C16SparseTally
