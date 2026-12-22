module
import all C13RimExterior

/-! Christian Hissibini, private. Zero-contact vertices in one
independent exterior family can be combined with five rim vertices. -/
namespace Erdos556External.C13ZeroEleven

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13RimExterior
set_option autoImplicit false

private def fiveRim : Fin 5 ↪ Fin 11 :=
  ⟨fun i=>⟨2*i.val,by have h:=i.isLt;omega⟩,
    fun a b eq=>Fin.ext (by have h := congrArg Fin.val eq;change 2*a.val=2*b.val at h;omega)⟩

private theorem noRimEdge : ∀ i j : Fin 5,Erdos556.next (fiveRim i)≠fiveRim j := by
  decide +kernel

theorem zero_cap {n : Nat} (G : Graph n) (r : Rim G 11) (E : Exterior G r)
    (shorter : MissingShorterOdd G 11) (stable : StableCap (relation G) 20)
    (S : Finset (Fin (n-11))) (independent : ∀ u∈S,∀ v∈S,¬(relation E.graph).Adj u v)
    (zeroes : ∀ i∈S,E.contact i=0) : S.card≤15 := by
  classical
  let R : Finset (Fin n) := Finset.univ.map (fiveRim.trans r.vertices)
  let U : Finset (Fin n) := S.map E.label
  have apart : Disjoint R U := Finset.disjoint_left.mpr (by
    intro x hx hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,same⟩ := Finset.mem_map.mp hu
    exact E.fresh j (fiveRim i) same.symm)
  have noRim (x : Fin n) (hx : x∈R) (y : Fin n) (hy : y∈R) : ¬(relation G).Adj x y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
    intro edge
    have missing := chord_absent G r (by decide) shorter (fiveRim i) (fiveRim j)
      (noRimEdge i j) (noRimEdge j i)
    exact Bool.false_ne_true (missing.symm.trans edge)
  have noExterior (x : Fin n) (hx : x∈U) (y : Fin n) (hy : y∈U) : ¬(relation G).Adj x y := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact independent i hi j hj
  have noCross (x : Fin n) (hx : x∈R) (y : Fin n) (hy : y∈U) : ¬(relation G).Adj x y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    intro edge
    have hit : fiveRim i∈touches r (E.label j) := (touches_iff r _ _).mpr edge
    have positive := Finset.card_pos.mpr ⟨_,hit⟩
    change 0<E.contact j at positive
    have zero := zeroes j hj
    omega
  have joined : ∀ x∈R∪U,∀ y∈R∪U,¬(relation G).Adj x y := by
    intro x hx y hy edge
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact noRim x hx y hy edge
    · exact noCross x hx y hy edge
    · exact noCross y hy x hx ((relation G).symmetric edge)
    exact noExterior x hx y hy edge
  have bound := stable (R∪U) joined
  rw [Finset.card_union_of_disjoint apart] at bound
  dsimp only [R,U] at bound
  rw [Finset.card_map,Finset.card_map,Finset.card_univ,Fintype.card_fin] at bound
  omega

#print axioms zero_cap

end Erdos556External.C13ZeroEleven
