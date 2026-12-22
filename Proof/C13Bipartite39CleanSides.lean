module
import all C13Bipartite39CommonAnchor

/-! Christian Hissibini, private. Recruit the two physical clean
19-vertex shores and ten exterior witnesses for the two-colour bridge. -/
namespace Erdos556External.C13Bipartite39CleanSides

open RamseyC9 ExteriorBlockReduction
open C13BipartiteBlock (StableCap)
open C13BipartiteDefects (side independent member)
set_option autoImplicit false

structure Clean (G : Graph 49) where
  A : Finset (Fin 49)
  B : Finset (Fin 49)
  W : Finset (Fin 49)
  aSize : A.card=19
  bSize : B.card=19
  wSize : W.card=10
  apart : Disjoint A B
  wA : Disjoint W A
  wB : Disjoint W B
  noInsideA : ∀ x∈A,∀ y∈A,¬G.Adj x y
  noInsideB : ∀ x∈B,∀ y∈B,¬G.Adj x y
  noAcrossA : ∀ w∈W,∀ a∈A,¬G.Adj w a
  noAcrossB : ∀ w∈W,∀ b∈B,¬G.Adj w b

theorem recruit (G : Graph 49) (label : Fin 39 ↪ Fin 49) (stable : StableCap G 20)
    (two : (G.induced label).IsTwoConnected) (bip : (G.induced label).Bipartite)
    (dense : 337≤(G.induced label).edgeCount) (avoid : ¬ContainsExact G 13)
    (one : ∀ x,(∀ i,label i≠x) → ∀ i j,G.Adj x (label i) → G.Adj x (label j) → i=j) :
    Nonempty (Clean G) := by
  classical
  obtain ⟨part,c,left,right,proper,attach,away,_⟩ :=
    C13Bipartite39Exterior.shape G label stable bip one
  obtain ⟨anchor,common⟩ := C13Bipartite39CommonAnchor.common G label stable two bip dense avoid one
  let W := Finset.univ \ Finset.univ.map label
  have out (x : Fin 49) : x∈W ↔ ∀ i,label i≠x := by simp [W,Finset.mem_map]
  have wSize : W.card=10 := by
    unfold W
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_map]
    simp
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<W.card by omega)
  have wOut := (out w).mp hw
  obtain ⟨p,site,link⟩ := attach w wOut
  have aOn : anchor∈side part (!c) := one w wOut p anchor link (common w wOut) ▸ site
  let A := (side part c).map label
  let B := ((side part (!c)).erase anchor).map label
  have smallX (x : Fin 49) (hx : x∈A) := Finset.mem_map.mp hx
  have smallY (x : Fin 49) (hx : x∈B) := Finset.mem_map.mp hx
  have separate {i : Fin 39} (a : i∈side part c) (b : i∈side part (!c)) : False := by
    have h := ((member part c i).mp a).symm.trans ((member part (!c) i).mp b)
    cases c <;> simp at h
  have stableA (x : Fin 49) (hx : x∈A) (y : Fin 49) (hy : y∈A) : ¬G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := smallX x hx
    obtain ⟨j,hj,rfl⟩ := smallX y hy
    exact independent (G.induced label) part proper c i hi j hj
  have stableB (x : Fin 49) (hx : x∈B) (y : Fin 49) (hy : y∈B) : ¬G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := smallY x hx
    obtain ⟨j,hj,rfl⟩ := smallY y hy
    exact independent (G.induced label) part proper (!c) i (Finset.mem_of_mem_erase hi)
      j (Finset.mem_of_mem_erase hj)
  refine ⟨⟨A,B,W,?_,?_,wSize,?_,?_,?_,stableA,stableB,?_,?_⟩⟩
  · simpa only [A,Finset.card_map] using left
  · change (((side part (!c)).erase anchor).map label).card=19
    rw [Finset.card_map,Finset.card_erase_of_mem aOn,right]
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := smallX x hx
    obtain ⟨j,hj,eq⟩ := smallY (label i) hy
    exact separate hi (label.injective eq ▸ Finset.mem_of_mem_erase hj)
  · apply Finset.disjoint_left.mpr
    intro x hw ax
    obtain ⟨i,_,eq⟩ := smallX x ax
    exact (out x).mp hw i eq
  · apply Finset.disjoint_left.mpr
    intro x hw bx
    obtain ⟨i,_,eq⟩ := smallY x bx
    exact (out x).mp hw i eq
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := smallX y hy
    exact away x ((out x).mp hx) i hi
  intro x hx y hy edge
  obtain ⟨i,hi,rfl⟩ := smallY y hy
  have outer := (out x).mp hx
  exact (Finset.mem_erase.mp hi).1 (one x outer i anchor edge (common x outer))

#print axioms recruit
end Erdos556External.C13Bipartite39CleanSides
