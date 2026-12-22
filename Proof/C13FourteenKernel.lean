module
import all C13ParityChordTransport
import all C13SevenNearCliquePaths
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. Extract the 6+7 two-colour kernel
from an actual 14-cycle with at most one missing edge. -/
namespace Erdos556External.C13FourteenKernel

open Erdos556 C13ParityChordTrace
open C13ParityChordTransport (edge_match)
open C13LongChordHole (isEdge)
open C13PathsOnDisjointSets (On)
set_option autoImplicit false

structure Kernel (paint : Paint) (hole : Edge) where
  A : Finset (Fin 14)
  B : Finset (Fin 14)
  small : A.card=6
  large : B.card=7
  apart : Disjoint A B
  greenA : ∀ u∈A,∀ v∈A,u≠v → edge u v≠hole → paint u v=some true
  greenB : ∀ u∈B,∀ v∈B,u≠v → edge u v≠hole → paint u v=some true
  across : ∀ u∈A,∀ v∈B,edge u v≠hole → paint u v=some false

private def shore (b : Fin 2) : Fin 7↪Fin 14 :=
  ⟨fun i=>⟨2*i.val+b.val,by omega⟩,by
    intro i j eq
    have same := congrArg Fin.val eq
    change 2*i.val+b.val=2*j.val+b.val at same
    exact Fin.ext (by omega)⟩

private theorem shoreApart (i j : Fin 7) : shore 0 i≠shore 1 j := by
  intro eq
  have same := congrArg Fin.val eq
  change 2*i.val+0=2*j.val+1 at same
  omega

theorem recruit (paint : Paint) (symmetric : ∀ u v,paint u v=paint v u)
    (h₁ h₂ : Fin 14) (hole : eval paint (edge h₁ h₂)=none)
    (palette : ∀ e,edge e.1 e.2≠edge h₁ h₂→e.1≠e.2→∃ c,eval paint e=some c)
    (avoid : Avoid paint) (rim : ∀ i,paint i (Erdos556.next i)=some false) :
    Nonempty (Kernel paint (edge h₁ h₂)) := by
  classical
  let G : RamseyC9.Graph 14 :=
    ⟨fun x y=>x≠y ∧ paint x y=some true,fun {x y} e=>⟨e.1.symm,(symmetric y x).trans e.2⟩,
      fun x e=>e.1 rfl⟩
  have parity (b : Fin 2) (i j : Fin 7) (ne : i≠j)
      (present : edge (shore b i) (shore b j)≠edge h₁ h₂) :
      G.Adj (shore b i) (shore b j) := by
    have distinct : shore b i≠shore b j := fun eq=>ne ((shore b).injective eq)
    have even : (shore b i).val%2=(shore b j).val%2 := by change (2*i.val+b.val)%2=(2*j.val+b.val)%2;omega
    obtain ⟨col,w⟩ := palette (shore b i,shore b j) present distinct
    refine ⟨distinct,?_⟩
    cases col
    · exact (C13ParityChordTransport.no_red_parity paint symmetric h₁ h₂ hole palette avoid rim _ _
        distinct even w).elim
    exact w
  have paths (b : Fin 2) (i j : Fin 7) (ne : i≠j) (n : Fin 2) :
      Nonempty (On G (5+n.val) (shore b i) (shore b j) (Set.range (shore b))) := by
    by_cases hit : ∃ a v,edge (shore b a) (shore b v)=edge h₁ h₂
    · obtain ⟨a,v,eq⟩ := hit
      have solid (u z : Fin 7) (diff : u≠z) (miss : ¬isEdge a v u z) :
          G.Adj (shore b u) (shore b z) := by
        apply parity b u z diff
        intro matchHole
        have matchEdge := (edge_match _ _ _ _).mp (eq.trans matchHole.symm)
        exact miss (matchEdge.imp (fun ⟨h,k⟩=>⟨(shore b).injective h,(shore b).injective k⟩)
          (fun ⟨h,k⟩=>⟨(shore b).injective h,(shore b).injective k⟩))
      obtain ⟨p,inside⟩ := C13SevenNearCliquePaths.linked G (shore b) i j a v ne solid n
      exact ⟨⟨p,inside⟩⟩
    obtain ⟨p,inside⟩ := C13SevenNearCliquePaths.linked G (shore b) i j 0 0 ne
      (fun u z diff _=>parity b u z diff (fun eq=>hit ⟨u,z,eq⟩)) n
    exact ⟨⟨p,inside⟩⟩
  have noCross {a a' b b' : Fin 7} (aa : a≠a') (bb : b≠b')
      (one : G.Adj (shore 0 a) (shore 1 b))
      (two : G.Adj (shore 0 a') (shore 1 b')) : False := by
    obtain ⟨p⟩ := paths 0 a a' aa 0
    obtain ⟨q⟩ := paths 1 b' b bb.symm 1
    have apart : Disjoint (Set.range (shore 0)) (Set.range (shore 1)) := Set.disjoint_left.mpr (by
      rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
      exact shoreApart i j eq.symm)
    let merged := C13PathsOnDisjointSets.connect p q apart two
    exact avoid merged.path.vertex true merged.path.injective
      (fun i=>(G.cycle_embedding_of_closed_path merged.path (G.symmetric one) i).2)
  let L : Finset (Fin 14) := Finset.univ.map (shore 0)
  let R : Finset (Fin 14) := Finset.univ.map (shore 1)
  have lSize : L.card=7 := by simp [L]
  have rSize : R.card=7 := by simp [R]
  have apart : Disjoint L R := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hy
    exact shoreApart i j eq.symm)
  have greenSide (b : Fin 2) (x : Fin 14) (hx : x∈Finset.univ.map (shore b))
      (y : Fin 14) (hy : y∈Finset.univ.map (shore b)) (ne : x≠y) (present : edge x y≠edge h₁ h₂) :
      paint x y=some true := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
    exact (parity b i j (fun eq=>ne (congrArg (shore b) eq)) present).2
  have redOfNonGreen (x y : Fin 14) (nonloop : x≠y) (present : edge x y≠edge h₁ h₂)
      (notGreen : ¬G.Adj x y) : paint x y=some false := by
    obtain ⟨val,h⟩ := palette (x,y) present nonloop
    cases val
    · exact h
    exact (notGreen ⟨nonloop,h⟩).elim
  have fromLeft (i : Fin 7) (no : ∀ a b,a≠i→¬G.Adj (shore 0 a) (shore 1 b)) : Nonempty (Kernel paint (edge h₁ h₂)) := by
    let A := L.erase (shore 0 i)
    have aSub : A⊆L := Finset.erase_subset ..
    have center : shore 0 i∈L := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    refine ⟨⟨A,R,by rw [Finset.card_erase_of_mem center,lSize],rSize,Disjoint.mono_left aSub apart,
      fun x hx y hy=>greenSide 0 x (aSub hx) y (aSub hy),greenSide 1,?_⟩⟩
    intro x hx y hy present
    have notCenter := (Finset.mem_erase.mp hx).1
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp (aSub hx)
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
    exact redOfNonGreen _ _ (shoreApart a b) present (no a b (fun eq=>notCenter (congrArg (shore 0) eq)))
  have fromRight (j : Fin 7) (no : ∀ a b,b≠j→¬G.Adj (shore 0 a) (shore 1 b)) : Nonempty (Kernel paint (edge h₁ h₂)) := by
    let A := R.erase (shore 1 j)
    have aSub : A⊆R := Finset.erase_subset ..
    have center : shore 1 j∈R := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    refine ⟨⟨A,L,by rw [Finset.card_erase_of_mem center,rSize],lSize,Disjoint.mono_left aSub apart.symm,
      fun x hx y hy=>greenSide 1 x (aSub hx) y (aSub hy),greenSide 0,?_⟩⟩
    intro x hx y hy present
    have notCenter := (Finset.mem_erase.mp hx).1
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp (aSub hx)
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hy
    exact redOfNonGreen _ _ (shoreApart a b).symm present
      (fun h=>no a b (fun eq=>notCenter (congrArg (shore 1) eq)) (G.symmetric h))
  by_cases entry : ∃ a b,G.Adj (shore 0 a) (shore 1 b)
  · obtain ⟨a,b,link⟩ := entry
    by_cases different : ∃ u v,u≠a ∧ G.Adj (shore 0 u) (shore 1 v)
    · obtain ⟨u,v,ua,other⟩ := different
      have vb : v=b := by by_contra ne;exact noCross ua ne other link
      subst v
      apply fromRight b
      intro i j jb edge
      by_cases same : i=a
      · subst i
        exact noCross ua jb.symm other edge
      exact noCross same jb edge link
    apply fromLeft a
    exact fun i j diff edge=>different ⟨i,j,diff,edge⟩
  apply fromLeft 0
  exact fun i j _ edge=>entry ⟨i,j,edge⟩

#print axioms recruit
end Erdos556External.C13FourteenKernel
