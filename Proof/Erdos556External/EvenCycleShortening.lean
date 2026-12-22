module
import all Erdos556External.OddCycleShortening
import all Erdos556External.EvenCycleParity

/-! Private #556, Christian Hissibini. Necessary consecutive-cycle descent.
Károlyi--Rosta Lemma2.1(2), only r>=4 needed here. The no-odd-cycle
branch reuses the proved parity kernel and constructs the complete-cut
cycle. The r=3 case is outside this selected consumer, not claimed.
WIP, outside admitted inventory.
-/
namespace Erdos556External.EvenCycleShortening
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem cycle_in_kernel_cut {N r : Nat} (three : 3≤r) (G : Graph N)
    (P : Fin (r-1) → Fin N) (Q : Fin r → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (apart : ∀ i j,P i≠Q j) (cut : ∀ i j,G.Adj (P i) (Q j)) :
    ContainsExact G (2*r-2) := by
  let outer := fun i : Fin (r-2+1) => P ⟨i.val,by have := i.isLt;omega⟩
  let inner := fun i : Fin (r-2) => Q ⟨i.val,by have := i.isLt;omega⟩
  have outerDistinct : Function.Injective outer := by
    intro i j equal
    exact Fin.ext (congrArg (fun k : Fin (r-1) => k.val) (pDistinct equal))
  have innerDistinct : Function.Injective inner := by
    intro i j equal
    exact Fin.ext (congrArg (fun k : Fin r => k.val) (qDistinct equal))
  let path := G.alternatingPath outer inner outerDistinct innerDistinct
    (fun i j => apart _ _) (fun i => cut _ _) (fun i => G.symmetric (cut _ _))
  let last : Fin r := ⟨r-2,by omega⟩
  have fresh : ∀ i,path.vertex i≠Q last := by
    intro i
    change (if hi : i.val%2=0 then outer ⟨i.val/2,by omega⟩ else inner ⟨i.val/2,by omega⟩)≠Q last
    split
    · exact apart _ _
    · intro equal
      have value := congrArg (fun k : Fin r => k.val) (qDistinct equal)
      change i.val/2=r-2 at value
      have bound := i.isLt
      omega
  let full := path.snoc (Q last) fresh (cut _ last)
  have closes : G.Adj (Q last) (outer 0) := G.symmetric (cut _ last)
  have actual : ContainsExact G (2*(r-2)+1+1) :=
    ⟨full.vertex,full.injective,G.cycle_embedding_of_closed_path full closes⟩
  have length : 2*(r-2)+1+1=2*r-2 := by omega
  rwa [length] at actual

private theorem shorten_odd {N r : Nat} (four : 4≤r) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (odd : ContainsExact G (2*r-1)) :
    ContainsExact G (2*r-2) ∨ ContainsExact H (2*r-2) := by
  have indexLength : 2*r-1=2*(r-1)+1 := by omega
  rw [indexLength] at odd
  obtain ⟨cycle,distinct,rim⟩ := odd
  have answer := OddCycleShortening.even_cycle_of_odd_cycle (by omega) G H cycle distinct rim
    (fun i j different => covers _ _ (fun equal => different (distinct equal)))
  have length : 2*(r-1)=2*r-2 := by omega
  rwa [length] at answer

theorem shorten_even_cycle_by_two {N r : Nat} (four : 4≤r) (G H : Graph N)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (even : ContainsExact G (2*r)) :
    ContainsExact G (2*r-2) ∨ ContainsExact H (2*r-2) := by
  classical
  by_cases oddG : ContainsExact G (2*r-1)
  · exact shorten_odd four G H covers oddG
  by_cases oddH : ContainsExact H (2*r-1)
  · exact (shorten_odd four H G (fun x y different => (covers x y different).symm) oddH).symm
  obtain ⟨cycle,distinct,rim⟩ := even
  obtain ⟨P,Q,pDistinct,qDistinct,_,_,apart,_,_,cut⟩ :=
    EvenCycleParity.two_clique_kernel_of_even_cycle (by omega) G H cycle distinct rim
      (fun i j different => covers _ _ (fun equal => different (distinct equal))) oddG oddH
  exact Or.inl (cycle_in_kernel_cut (by omega) G P Q pDistinct qDistinct apart cut)

#check shorten_even_cycle_by_two
#print axioms shorten_even_cycle_by_two
end Erdos556External.EvenCycleShortening
