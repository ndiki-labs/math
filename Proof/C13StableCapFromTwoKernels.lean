module
import all C13BalancedKernel
import all C13BipartiteBlock
import all Erdos556External.StableSetKernelCases

/-! Christian Hissibini, private. Recruit the actual two-colour
kernel of a stable of order 21. The balanced case is discharged
by the previously checked proof. The two asymmetric cases stay explicit. -/
namespace Erdos556External.C13StableCapFromTwoKernels

open Erdos556 C13BipartiteBlock
set_option autoImplicit false

def KernelExclusion (a b : Nat) : Prop :=
  ∀ (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (red green blue : Fin 3),red≠green → red≠blue → green≠blue →
    ∀ (A B : List (Fin 49)) (q : Fin 49),
    (q::(A++B)).Nodup → A.length=a → B.length=b →
    (∀ x∈A,∀ y∈A,x≠y → colour x y=blue) →
    (∀ x∈B,∀ y∈B,x≠y → colour x y=blue) →
    (∀ x∈A,∀ y∈B,colour x y=green) →
    (∀ x∈A++B,colour q x≠red) →
    MonochromaticCycle 13 colour

theorem stable_cap (eight : KernelExclusion 8 12) (nine : KernelExclusion 9 11)
    (colour : EdgeColouring 49) (symm : ∀ u v,colour u v=colour v u)
    (avoid : ¬MonochromaticCycle 13 colour) (red : Fin 3) :
    StableCap (RamseyC9.colourGraph colour symm red) 20 := by
  classical
  intro W stable
  by_contra! large
  let host := W.toList.take 21
  have hostSize : host.length=21 := by
    simp only [host,List.length_take,Finset.length_toList,Nat.min_eq_left (show 21≤W.card by omega)]
  have hostND : host.Nodup := W.nodup_toList.take
  have safe (x : Fin 49) (hx : x∈host) (y : Fin 49) (hy : y∈host) (different : x≠y) :
      colour x y≠red := fun edge=>
    stable x (Finset.mem_toList.mp (List.mem_of_mem_take hx))
      y (Finset.mem_toList.mp (List.mem_of_mem_take hy)) ⟨different,edge⟩
  obtain ⟨green,blue,rg,rb,gb⟩ : ∃ g b : Fin 3,red≠g ∧ red≠b ∧ g≠b :=
    (by decide +kernel : ∀ r : Fin 3,∃ g b : Fin 3,r≠g ∧ r≠b ∧ g≠b) red
  have palette : ∀ x∈host,∀ y∈host,x≠y → colour x y=green ∨ colour x y=blue := by
    intro x hx y hy ne
    exact (CliqueKernelClosure.colour_palette red green blue (colour x y) rg rb gb).resolve_left
      (safe x hx y hy ne)
  obtain ⟨q,A,B,nd,cover,orders,joined⟩ :=
    StableSetKernelCases.recruit_three_order_cases (m:=6) (by decide) colour symm green blue gb
      host hostND hostSize palette avoid
  have inside := List.nodup_append.mp (List.nodup_cons.mp nd).2
  have qSafe (x : Fin 49) (hx : x∈A++B) : colour q x≠red :=
    safe q ((cover q).mpr (by simp)) x ((cover x).mpr (List.mem_cons_of_mem _ hx))
      (fun eq=>(List.nodup_cons.mp nd).1 (eq.symm ▸ hx))
  have dispatch (green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
      (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
      (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
      (cut : ∀ x∈A,∀ y∈B,colour x y=green) : MonochromaticCycle 13 colour := by
    rcases orders with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
    · exact eight colour symm red green blue rg rb gb A B q nd ha hb aClique bClique cut qSafe
    · exact nine colour symm red green blue rg rb gb A B q nd ha hb aClique bClique cut qSafe
    exact C13BalancedKernel.cycle_of_balanced_cliques (by decide) colour symm red green blue
      rg rb gb A B inside.1 inside.2.1 inside.2.2 ha hb aClique bClique cut
  rcases joined with ⟨ha,hb,cut⟩|⟨ha,hb,cut⟩
  · exact avoid (dispatch blue green rb rg gb.symm ha hb cut)
  exact avoid (dispatch green blue rg rb gb ha hb cut)

set_option pp.fullNames true in
#check @stable_cap
#print axioms stable_cap

end Erdos556External.C13StableCapFromTwoKernels
