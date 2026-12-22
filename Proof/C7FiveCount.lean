module
import all C7FiveStep
namespace Erdos556External.C7FiveCount
open C7ThetaTrace C7ThetaRules C7FiveStep
open C12ShortCircumference (relation)
open C12RostaFrame C12RostaRed
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000
open scoped Classical BigOperators
variable {n δ : Nat} {G : RamseyC12.Graph n}

theorem count (bd : Floor (relation G) δ) (r : Rim G 5) (B : Finset (Fin n))
    (out : ∀ x∈B,outside r x) (member : ∀ x,outside r x→x∈B)
    (cap : ∀ x∈B,(touches r x).card≤2) :
    (∑ x∈B,(touches r x).card)≤B.card := by
  let D := B.filter (fun x=>2≤(touches r x).card)
  let Z := B.filter (fun x=>(touches r x).card=0)
  choose f far link using partner bd r
  have image : ∀ x∈D,f x∈Z := by
    intro x h
    obtain ⟨mem,many⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨member _ (far x),blank bd (out _ mem) (far x) (link x) many⟩
  have once : Set.InjOn f (↑D : Set (Fin n)) := by
    intro x hx z hz eq
    obtain ⟨ex,mx⟩ := Finset.mem_filter.mp hx
    obtain ⟨ez,mz⟩ := Finset.mem_filter.mp hz
    exact same bd (out _ ex) (far x) (out _ ez) (link x) (eq.symm ▸ link z) mx mz
  have pay : D.card≤Z.card := Finset.card_le_card_of_injOn f image once
  have numeric (d : Nat) (h : d≤2) : d+(if d=0 then 1 else 0)≤1+(if 2≤d then 1 else 0) := by
    split_ifs <;> omega
  have total := Finset.sum_le_sum (s:=B) fun x hx=>numeric _ (cap x hx)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at total
  change (∑ x∈B,(touches r x).card)+Z.card≤B.card+D.card at total
  omega

#print axioms count
end Erdos556External.C7FiveCount
