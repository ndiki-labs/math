module
import all C13Bipartite39BicolourInputs
import all C13StableClosesNineteen
import all C13FourteenKernel

/-! Christian Hissibini, private. Realize the two bicolour kernels
inside the original colour classes at order 39. -/
namespace Erdos556External.C13Bipartite39TwoKernels

open Erdos556 C13ParityChordTrace
open C13ParityChordTransport (edge_match)
set_option autoImplicit false

structure Kernel (colour : EdgeColouring 49) (outer inner : Fin 3) (S : Set (Fin 49)) where
  small : Finset (Fin 49)
  large : Finset (Fin 49)
  sizeSmall : small.card=6
  sizeLarge : large.card=7
  separate : Disjoint small large
  inSmall : ∀ x∈small,x∈S
  inLarge : ∀ x∈large,x∈S
  insideSmall : ∀ x∈small,∀ y∈small,x≠y → colour x y=inner
  insideLarge : ∀ x∈large,∀ y∈large,x≠y → colour x y=inner
  across : ∀ x∈small,∀ y∈large,colour x y=outer

private theorem one_kernel (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (outer inner : Fin 3) (difference : outer≠inner) (R : Fin 14↪Fin 49) {S : Set (Fin 49)}
    (below : ∀ i, R i∈S) (available : ∀ i j,i≠j → colour (R i) (R j)=outer ∨ colour (R i) (R j)=inner)
    (rim : ∀ i,colour (R i) (R (next i))=outer) (no13 : ¬MonochromaticCycle 13 colour) :
    Nonempty (Kernel colour outer inner S) := by
  classical
  let paint (i j : Fin 14) : Option Bool := if i=j then none
    else some (decide (colour (R i) (R j)=inner))
  have symmetric (i j : Fin 14) : paint i j=paint j i := by
    by_cases same : i=j
    · subst j
      rfl
    simp [paint,same,Ne.symm same,symm (R i) (R j)]
  have missing (i j : Fin 14) (ne : i≠j) : edge i j≠edge 0 0 := by
    intro eq
    rcases (edge_match _ _ _ _).mp eq with ⟨a,b⟩|⟨a,b⟩
    · exact ne (a.trans b.symm)
    exact ne (a.trans b.symm)
  have is_colour (i j : Fin 14) (c : Bool) (h : paint i j=some c) :
      colour (R i) (R j)=(if c then inner else outer) := by
    by_cases same : i=j
    · simp [paint,same] at h
    cases c
    · have dif : colour (R i) (R j)≠inner := by simpa [paint,same] using h
      exact (available i j same).resolve_right dif
    simpa [paint,same] using h
  obtain ⟨K⟩ := C13FourteenKernel.recruit paint symmetric 0 0
    (by rw [actual_edge paint symmetric];simp [paint])
    (fun e _ ne=>by rw [eval];exact ⟨_,ite_eq_right ne⟩)
    (fun w flag distinct m=>no13 ⟨R∘w,R.injective.comp distinct,if flag then inner else outer,
           fun i=>is_colour _ _ flag (m i)⟩)
    (fun i=>by simp [paint,next_ne (by decide : 2≤14) i,rim i,difference])
  have inside (T : Finset (Fin 14)) (x : Fin 49) (mem : x∈T.map R) : x∈S := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp mem
    exact below i
  have coloured (T : Finset (Fin 14))
      (adj : ∀ u∈T,∀ v∈T,u≠v → edge u v≠edge 0 0 → paint u v=some true) :
      ∀ x∈T.map R,∀ y∈T.map R,x≠y→colour x y=inner := by
    intro x hx y hy distinct
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    have ne : i≠j := fun eq=>distinct (congrArg R eq)
    exact is_colour _ _ true (adj i hi j hj ne (missing i j ne))
  refine ⟨⟨K.A.map R,K.B.map R,by simpa using K.small,by simpa using K.large,?_,
    inside K.A,inside K.B,coloured K.A K.greenA,coloured K.B K.greenB,?_⟩⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,h⟩ := Finset.mem_map.mp hy
    exact Finset.disjoint_left.mp K.apart hi (R.injective (h.trans eq.symm) ▸ hj)
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  have ne : i≠j := fun eq=>Finset.disjoint_left.mp K.apart hi (eq.symm ▸ hj)
  exact is_colour _ _ false (K.across i hi j hj (missing i j ne))

theorem both (stability : C13StableClosesNineteen.Stability)
    (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red≠green) (no13 : ¬MonochromaticCycle 13 colour)
    (S : C13Bipartite39BicolourInputs.Input colour red green) :
    ∃ (cA dA cB dB : Fin 3),
      (cA=red ∧ dA=green ∨ cA=green ∧ dA=red) ∧
      (cB=red ∧ dB=green ∨ cB=green ∧ dB=red) ∧
      Nonempty (Kernel colour cA dA (Set.range S.A)) ∧
      Nonempty (Kernel colour cB dB (Set.range S.B)) := by
  have run (side : Fin 19↪Fin 49)
      (palette : ∀ i j,i≠j→colour (side i) (side j)=red ∨ colour (side i) (side j)=green) :
      ∃ c d,(c=red ∧ d=green ∨ c=green ∧ d=red) ∧ Nonempty (Kernel colour c d (Set.range side)) := by
    let paint (i j : Fin 19) := colour (side i) (side j)
    have noLocal : ¬MonochromaticCycle 13 paint := by
      rintro ⟨f,once,c,cycle⟩
      exact no13 ⟨side∘f,side.injective.comp once,c,cycle⟩
    obtain ⟨f,once,c,rim⟩ := C13StableClosesNineteen.cycle stability paint
      (fun i j=>symm (side i) (side j)) red green different 0 0
      (fun i j ne _=>palette i j ne) noLocal
    let R : Fin 14↪Fin 49 := ⟨side∘f,side.injective.comp once⟩
    have below (i : Fin 14) : R i∈Set.range side := ⟨f i,rfl⟩
    have available (i j : Fin 14) (ne : i≠j) : colour (R i) (R j)=red ∨ colour (R i) (R j)=green :=
      palette _ _ (fun eq=>ne (once eq))
    have choice : c=red ∨ c=green := (rim 0).symm ▸ available 0 (next 0) (next_ne (by decide) 0)
    rcases choice with h|h
    · subst c
      exact ⟨red,green,Or.inl ⟨rfl,rfl⟩,
        one_kernel colour symm red green different R below available rim no13⟩
    subst c
    exact ⟨green,red,Or.inr ⟨rfl,rfl⟩,
      one_kernel colour symm green red different.symm R below
        (fun i j ne=>(available i j ne).symm) rim no13⟩
  obtain ⟨cA,dA,pA,kA⟩ := run S.A S.insideA
  obtain ⟨cB,dB,pB,kB⟩ := run S.B S.insideB
  exact ⟨cA,dA,cB,dB,pA,pB,kA,kB⟩

set_option pp.fullNames true in
#check @both
#print axioms both
end Erdos556External.C13Bipartite39TwoKernels
