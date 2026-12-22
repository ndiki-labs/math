module
import all C13CliqueEightAnchors
import all C13CliqueThreeEdgeBudget

/-! Christian Hissibini, private. Charge the first and surplus
attachments to a real eight-clique. -/
namespace Erdos556External.C13CliqueEightAttachmentCharge

open RamseyC12 C12CliqueExteriorPaths C13CliqueNineShortBudget
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def bound (h : Nat) : Nat := min (6*h) (4*h+8)

theorem mono : Monotone bound := by
  intro x y order
  exact min_le_min (Nat.mul_le_mul_left _ order)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ order) _)

theorem paid {n : Nat} (G : Graph n) (f : Fin 8 ↪ Fin n) (S : Finset (Fin n))
    (outside : ∀ x∈S,x∉Set.range f)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noNine : ¬∃ g : Fin 9 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (avoid : ¬G.ContainsCycle 13) :
    directed G S (cliqueSet f) ≤ (S.filter (fun z=>0<(attachments G f z).card)).card+
      bound (S.filter (fun z=>2≤(attachments G f z).card)).card := by
  classical
  let a (z : Fin n) := (attachments G f z).card
  let M := S.filter (fun z=>2≤a z)
  let W := M.filter (fun z=>6≤a z)
  have markIncl : M⊆S := Finset.filter_subset _ _
  have per (x : Fin n) (hx : x∈S) : a x≤7 := C13CliqueEightAnchors.att_cap G f clique noNine (outside x hx)
  have packs : W.card≤4 := by
    by_contra! high
    obtain ⟨U,take,size⟩ := Finset.exists_subset_card_eq (show 5≤W.card by omega)
    let e : Fin 5 ≃ ↥U := (finCongr size.symm).trans U.equivFin.symm
    let x : Fin 5 ↪ Fin n := ⟨fun i=>(e i).val,fun _ _ h=>e.injective (Subtype.ext h)⟩
    have mem (i : Fin 5) : x i∈W := take (e i).property
    have clean (i : Fin 5) := outside (x i) (markIncl (Finset.mem_of_mem_filter _ (mem i)))
    have many (i : Fin 5) : 6≤(attachments G f (x i)).card := (Finset.mem_filter.mp (mem i)).2
    exact avoid (C13CliqueEightAnchors.closes G f clique x clean many)
  have total : (∑ x∈S,(a x-1))=∑ x∈M,(a x-1) := by
    unfold M
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    split <;> omega
  have six : (∑ x∈M,(a x-1))≤6*M.card := by
    have all := Finset.sum_le_sum (s:=M) (fun x hx=>show a x-1≤6 by have := per x (markIncl hx);omega)
    simpa [Nat.mul_comm] using all
  have point (z : Fin n) (hz : z∈M) : a z-1≤4+(if z∈W then 2 else 0) := by
    by_cases yes : z∈W
    · have := per z (markIncl hz)
      rw [ite_eq_left yes]
      omega
    have light : ¬6≤a z := fun h=>yes (Finset.mem_filter.mpr ⟨hz,h⟩)
    rw [ite_eq_right yes]
    omega
  have charged := Finset.sum_le_sum (s:=M) point
  have select : M.filter (fun z=>z∈W)=W := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun hw=>⟨Finset.mem_of_mem_filter _ hw,hw⟩⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,←Finset.sum_filter,
    select,Finset.sum_const,Nat.nsmul_eq_mul] at charged
  have first (z : Fin n) : a z=(if 0<a z then 1 else 0)+(a z-1) := by split <;> omega
  have exactCount : (∑ z∈S,a z)=∑ z∈S,((if 0<a z then 1 else 0)+(a z-1)) :=
    Finset.sum_congr rfl (fun z _=>first z)
  rw [clique_cut,show (∑ z∈S,(attachments G f z).card)=∑ z∈S,a z from rfl,exactCount,
      Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,total]
  apply Nat.add_le_add_left
  change (∑ x∈M,(a x-1))≤bound M.card
  unfold bound
  exact le_min six (by omega)

#print axioms paid
end Erdos556External.C13CliqueEightAttachmentCharge
