module
import all C12CliqueHereditaryCut

/-! Christian Hissibini, private. Count the actual cut of the clique
when all exterior attachments lie in the ear and at one vertex. -/
namespace Erdos556External.C12CliqueCutSupport

open RamseyC12 C12CliqueEar C12CliqueExteriorPaths C12CliqueCutPacking C12CliqueHereditaryCut
open scoped BigOperators
set_option autoImplicit false

private theorem budget_three : ∀ n : Fin 46,36≤n.val →
    pairBudget 3+ceiling (n.val-3)+24≤ceiling n.val := by decide +kernel

private theorem budget_four : ∀ n : Fin 46,36≤n.val →
    pairBudget 4+ceiling (n.val-4)+30≤ceiling n.val := by decide +kernel

theorem paid {r k : Nat} (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) {f : Fin r→Fin n.val} (once : Function.Injective f)
    (size : r=3 ∨ r=4) {kp : 1≤k} (A : Ear G f k kp) (z : Fin n.val)
    (closed : ∀ x∈outside f,x∉Set.range A.interior → x≠z → (attachments G f x).card=0) :
    (if r=3 then 25 else 31)≤
      (∑ i : Fin k,(attachments G f (A.interior i)).card)+
        (if z∈outside f ∧ z∉Set.range A.interior then (attachments G f z).card else 0) := by
  classical
  let R := outside f
  let I := Finset.univ.image A.interior
  let card (x : Fin n.val) := (attachments G f x).card
  have inI (x : Fin n.val) : x∈I ↔ x∈Set.range A.interior := by simp [I,Set.mem_range]
  have included : I⊆R := by
    intro x hx
    obtain ⟨i,eq⟩ := (inI x).mp hx
    rw [←eq]
    exact outside_spec.mpr (A.outside i)
  have base : (∑ x∈I,card x)=∑ i : Fin k,card (A.interior i) := by
    dsimp only [I]
    exact Finset.sum_image (fun a _ b _ eq=>A.distinct eq)
  have tail : (∑ x∈R\I,card x) ≤ (if z∈R\I then card z else 0) := by
    have step (x : Fin n.val) (hx : x∈R\I) : card x ≤ (if x=z then card z else 0) := by
      by_cases equal : x=z
      · simp [equal]
      rw [ite_eq_right equal]
      obtain ⟨hxR,hxI⟩ := Finset.mem_sdiff.mp hx
      exact (closed x hxR (fun h=>hxI ((inI x).mpr h)) equal).le
    exact (Finset.sum_le_sum step).trans (by rw [Finset.sum_ite_eq'])
  have split : (∑ x∈R\I,card x)+(∑ x∈I,card x)=∑ x∈R,card x :=
    Finset.sum_sdiff included
  have total := (cut_budget n r (by omega) G minimal f once).2
  have complement : z∈R\I ↔ z∈outside f ∧ z∉Set.range A.interior := by
    rw [Finset.mem_sdiff,inI]
  rw [if_congr complement rfl rfl] at tail
  change ceiling n.val<pairBudget r+ceiling (n.val-r)+∑ x∈R,card x at total
  change (if r=3 then 25 else 31)≤(∑ i : Fin k,card (A.interior i))+
    (if z∈outside f ∧ z∉Set.range A.interior then card z else 0)
  rcases size with rfl | rfl
  · have h := budget_three n large
    rw [if_pos rfl]
    omega
  have h := budget_four n large
  rw [if_neg (by decide : (4 : Nat)≠3)]
  omega

#print axioms paid

end Erdos556External.C12CliqueCutSupport
