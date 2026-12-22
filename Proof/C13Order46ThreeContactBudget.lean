module
import all C13Order46ThreeFourShore
import all C13Order46ShortClean

/-! Christian Hissibini, private. On each clean shore, a row with
four contacts forces every other row on that shore down to two. -/
namespace Erdos556External.C13Order46ThreeContactBudget

open RamseyC12
open C13Order44DenseCut (DenseParts)
open C13Order44CleanFee (clean)
open C13SixGoodCut (kept)
open scoped Classical BigOperators
set_option autoImplicit false

private theorem shore {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → Nat)
    (size : 4≤S.card) (top : ∀ x∈S,f x≤6)
    (pair : ∀ {x y}, x∈S→y∈S→x≠y→3≤f x→4≤f y→False) :
    (∑ x∈S,f x)≤3*S.card := by
  by_cases high : ∃ y∈S,4≤f y
  · obtain ⟨y,here,big⟩ := high
    have each (x : ι) (hx : x∈S.erase y) : f x≤2 := by
      obtain ⟨ne,inS⟩ := Finset.mem_erase.mp hx
      by_contra! too
      exact pair inS here ne (by omega) big
    have estimate := Finset.sum_le_sum each
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem here] at estimate
    have split := Finset.sum_erase_add (s:=S) (a:=y) f here
    have last := top y here
    omega
  have each (x : ι) (hx : x∈S) : f x≤3 := by
    by_contra! large
    exact high ⟨x,hx,by omega⟩
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
  exact sum

theorem paid {n : Nat} {G : Graph n} {W : Finset (Fin n)} (D : DenseParts G W) (f : Fin n → Nat)
    (top : ∀ x∈W,f x≤6)
    (left : ∀ {x y}, x∈kept G D.A D.B 1→y∈kept G D.A D.B 1→x≠y→3≤f x→4≤f y→False)
    (right : ∀ {x y}, x∈kept G D.B D.A 1→y∈kept G D.B D.A 1→x≠y→3≤f x→4≤f y→False) :
    (∑ x∈W,f x)≤3*W.card+3*(W \ clean D).card := by
  classical
  let A := kept G D.A D.B 1
  let B := kept G D.B D.A 1
  let C := clean D
  let R := W \ C
  have u : A⊆D.A := Finset.filter_subset _ _
  have v : B⊆D.B := Finset.filter_subset _ _
  have sub : C⊆W := D.cover ▸ Finset.union_subset_union u v
  have intoA : A⊆W := fun _ hx=>sub (Finset.mem_union_left B hx)
  have intoB : B⊆W := fun _ hx=>sub (Finset.mem_union_right A hx)
  have ha := shore A f ((by decide : 4≤6).trans D.cleanA) (fun z hz=>top z (intoA hz)) left
  have hb := shore B f ((by decide : 4≤6).trans D.cleanB) (fun z hz=>top z (intoB hz)) right
  have apart : Disjoint A B := D.apart.mono u v
  have joined := Finset.sum_union (f:=f) apart
  have nClean := Finset.card_union_of_disjoint apart
  change (∑ x∈C,f x)=(∑ x∈A,f x)+(∑ x∈B,f x) at joined
  change C.card=A.card+B.card at nClean
  have cleanCost : (∑ x∈C,f x)≤3*C.card := by omega
  have dirtyCost := Finset.sum_le_sum (s:=R) (fun z hz=>top z (Finset.sdiff_subset hz))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at dirtyCost
  have sep : Disjoint C R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have cover : C∪R=W := Finset.union_sdiff_of_subset sub
  have both := Finset.sum_union (f:=f) sep
  have nAll := Finset.card_union_of_disjoint sep
  rw [cover] at both nAll
  change (∑ x∈W,f x)≤3*W.card+3*R.card
  omega

#print axioms paid
end Erdos556External.C13Order46ThreeContactBudget
