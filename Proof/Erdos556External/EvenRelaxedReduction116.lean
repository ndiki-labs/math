module
import all Erdos556External.EvenRelaxedCore116
import all Erdos556External.TriangleEvenCycle116Relaxed

/-! Private selected actual-colouring consumer, Christian Hissibini.
r85 threshold116, hereditary recruitment and high-connectivity triangle
branch, with the separately recorded relaxed ramp proof variant.
No core, triangle, bicycle, component bound or degree budget is supplied.
Triangle forcing and exclusion of small cuts remain explicit downstream
obligations. DRAFT until independent checks and admission pass. -/
namespace Erdos556External.EvenRelaxedReduction116
open Erdos556 Erdos556.OddWindows EvenRelaxedCore116
open scoped Classical
set_option autoImplicit false

def SmallCut {N k : Nat} {colour : EdgeColouring N}
    {symmetric : ∀x y,colour x y=colour y x} {blue : Fin 3}
    (H : Core k colour symmetric blue) : Prop :=
  ∃S : Set ↥({v : Fin N | v∈H.vertices}),S.ncard<26 ∧ ¬((coreGraph H).induce Sᶜ).Connected

def NoTriangle {N k : Nat} {colour : EdgeColouring N}
    {symmetric : ∀x y,colour x y=colour y x} {blue : Fin 3}
    (H : Core k colour symmetric blue) : Prop :=
  ∀triangle : Path (coreGraph H).Adj 3,
    ¬(coreGraph H).Adj (triangle.vertex 2) (triangle.vertex 0)

theorem recruit_obstruction {k : Nat} (large : 116≤k)
    (colour : EdgeColouring (8*k-3)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*k) colour) :
    ∃blue : Fin 3,∃H : Core k colour symmetric blue,SmallCut H ∨ NoTriangle H := by
  classical
  obtain ⟨blue,⟨H⟩⟩:=EvenRelaxedCore116.recruit large colour symmetric cycleFree
  refine ⟨blue,H,?_⟩
  by_cases cut : SmallCut H
  · exact Or.inl cut
  right
  have connected : ∀S : Set ↥({v : Fin (8*k-3) | v∈H.vertices}),
      S.ncard<26 → ((coreGraph H).induce Sᶜ).Connected := by
    intro S small
    by_contra absent
    exact cut ⟨S,small,absent⟩
  intro triangle close
  let V:=↥({v : Fin (8*k-3) | v∈H.vertices})
  let b:=offset k+1
  let δ:=(H.vertices.length+1)/4+b
  have bLong : 20≤b := by dsimp [b,offset];omega
  have kCap : k≤6*b+1 := by dsimp [b,offset];omega
  have sameOrder : Fintype.card V=Fintype.card {v : Fin (8*k-3) // v∈H.vertices}:=
    Fintype.card_congr (Equiv.refl _)
  have order : Fintype.card V=H.vertices.length:=
    sameOrder.trans (ActualCoreComponents.family_order H.vertices H.distinct)
  have minimum : ∀v : V,δ≤TwoPathExtension.degree (coreGraph H).Adj v:=core_degree H
  have lower : 4*k-2≤Fintype.card V := by rw [order];exact H.lower
  have density : Fintype.card V+4*b≤4*δ+2 := by rw [order];dsimp [δ];omega
  obtain ⟨vertices,injective,rim⟩:=TriangleEvenCycle116Relaxed.cycle_of_triangle
    (coreGraph H) large bLong kCap minimum lower density connected triangle close
  let actual : Fin (2*k) → Fin (8*k-3):=fun i=>((Fintype.equivFin V).symm (vertices i)).val
  apply cycleFree
  refine ⟨actual,?_,blue,?_⟩
  · intro i j same
    apply injective
    apply (Fintype.equivFin V).symm.injective
    exact Subtype.ext same
  · intro i
    exact (rim i).2

#check recruit_obstruction
#print axioms recruit_obstruction
end Erdos556External.EvenRelaxedReduction116
