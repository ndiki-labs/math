module
public meta import Lean.PrivateName
import all C13SixGoodCut
import all C13CliqueSixCoupledOrders
import all C13HamiltonianBipartiteRemainder

/-! Christian Hissibini, private. Prescribed short paths in the actual
exterior block eliminate its contacts to the anchors and the return. -/
namespace Erdos556External.C13SixGoodCutContacts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13SixGoodCut
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "denseSolo%" : term =>
  pure (Lean.mkPrivateNameCore `C13HamiltonianBipartiteRemainder
    `Erdos556External.C13HamiltonianBipartiteRemainder.solo |> Lean.mkIdent)

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

structure Cut (G : Graph n) (W : Finset (Fin n)) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  apart : Disjoint A B
  cover : A∪B=W
  t : Nat
  s : Nat
  leftRoom : max 6 (s+2)≤(kept G A B t).card
  rightRoom : max 6 (t+2)≤(kept G B A s).card
  leftPair : 6≤B.card-2*t
  rightPair : 6≤A.card-2*s

def good {W : Finset (Fin n)} (C : Cut G W) : Finset (Fin n) :=
  kept G C.A C.B C.t∪kept G C.B C.A C.s

theorem good_subset {W : Finset (Fin n)} (C : Cut G W) : good C⊆W := by
  have included : good C⊆C.A∪C.B := Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  intro x hx
  have there := included hx
  rwa [C.cover] at there

theorem routes {W : Finset (Fin n)} (C : Cut G W) {x y : Fin n} (hx : x∈good C) (hy : y∈good C)
    (ne : x≠y) {r : Nat} (lo : 1≤r) (hi : r≤5) :
    Nonempty (On (relation G) (2*r) x y (↑W : Set (Fin n))) ∨
    Nonempty (On (relation G) (2*r+1) x y (↑W : Set (Fin n))) := by
  have left : 6≤(kept G C.A C.B C.t).card := (le_max_left _ _).trans C.leftRoom
  have right : 6≤(kept G C.B C.A C.s).card := (le_max_left _ _).trans C.rightRoom
  have lWidth : C.s+2≤(kept G C.A C.B C.t).card := (le_max_right _ _).trans C.leftRoom
  have rWidth : C.t+2≤(kept G C.B C.A C.s).card := (le_max_right _ _).trans C.rightRoom
  have rightCover : C.B∪C.A=W := (Finset.union_comm _ _).trans C.cover
  rcases Finset.mem_union.mp hx with l|rOn <;> rcases Finset.mem_union.mp hy with l'|r'
  · exact Or.inl (C.cover ▸ even G C.apart C.t lo (by omega) (by have := C.leftPair;omega) l l' ne)
  · exact Or.inr (C.cover ▸ odd G C.apart C.t C.s lo (by omega) (by have := C.leftPair;omega) lWidth l r')
  · exact Or.inr (rightCover ▸ odd G C.apart.symm C.s C.t lo (by omega) (by have := C.rightPair;omega) rWidth rOn l')
  exact Or.inl (rightCover ▸ even G C.apart.symm C.s lo (by omega) (by have := C.rightPair;omega) rOn r' ne)

theorem common_anchor {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6) (long : 11≤M.length)
    (fresh : ∀ x∈W,x∉Set.range f) {x y : Fin n} (hx : x∈good C) (hy : y∈good C) (ne : x≠y)
    {a b : Fin 6} (first : G.adj x (f a)=true) (last : G.adj y (f b)=true) : a=b := by
  by_contra diff
  rcases routes C hx hy ne (by decide : 1≤3) (by decide) with short|short
  · obtain ⟨P⟩ := short
    have impossible := M.minimal 6 (by decide)
        ⟨x,y,a,b,diff,first,last,P.path,fun i=>fresh _ (P.contained i)⟩
    omega
  obtain ⟨P⟩ := short
  have impossible := M.minimal 7 (by decide)
        ⟨x,y,a,b,diff,first,last,P.path,fun i=>fresh _ (P.contained i)⟩
  omega

theorem opposite_live_impossible {W : Finset (Fin n)} (C : Cut G W) (M : Shortest G f 6) (long : 11≤M.length)
    (fresh : ∀ x∈W,x∉Set.range f) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (hx : x∈kept G C.A C.B C.t) (hy : y∈kept G C.B C.A C.s)
    (u : 0<(attachments G f x).card) (v : 0<(attachments G f y).card) : False := by
  obtain ⟨a,inA⟩ := Finset.card_pos.mp u
  obtain ⟨b,inB⟩ := Finset.card_pos.mp v
  have xA : x∈C.A := Finset.mem_of_mem_filter _ hx
  have yB : y∈C.B := Finset.mem_of_mem_filter _ hy
  have ne : x≠y := fun eq=>Finset.disjoint_left.mp C.apart xA (eq.symm ▸ yB)
  have same := common_anchor C M long fresh (Finset.mem_union_left _ hx) (Finset.mem_union_right _ hy)
    ne (attached inA) (attached inB)
  subst b
  have left : 6≤(kept G C.A C.B C.t).card := (le_max_left _ _).trans C.leftRoom
  have collect : C.s+2≤(kept G C.A C.B C.t).card := (le_max_right _ _).trans C.leftRoom
  obtain ⟨P⟩ := odd G C.apart C.t C.s (by decide : 1≤5) left C.leftPair collect hx hy
  let chain : On (relation G) 11 x y (↑W : Set (Fin n)) := C.cover ▸ P
  have aOut : f a∉W := fun h=>fresh _ h ⟨a,rfl⟩
  have sep : Disjoint (↑W : Set (Fin n)) ({f a} : Set (Fin n)) := Set.disjoint_left.mpr
    (fun _ h eq=>aOut (eq ▸ h))
  exact avoid (closes G (connect chain ((denseSolo%) G (f a)) sep (attached inB))
    ((G.symm _ _).trans (attached inA)))

#print axioms opposite_live_impossible
end Erdos556External.C13SixGoodCutContacts
