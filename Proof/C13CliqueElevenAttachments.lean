module
import all C13CliqueEar
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. At a clique of eleven vertices, the
exterior vertices with multiple labels have disjoint neighborhoods and
have no exterior neighbors carrying any clique label. -/
namespace Erdos556External.C13CliqueElevenAttachments

open RamseyC12 C12CliqueEar C12CliqueExteriorPaths
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem two_vertices {n : Nat} (G : Graph n) (f : Fin 11 ↪ Fin n)
    {x y : Fin n} (xOut : x∉Set.range f) (yOut : y∉Set.range f)
    (edge : G.adj x y=true) {a b : Fin 11} (ne : a≠b)
    (xa : G.adj x (f a)=true) (yb : G.adj y (f b)=true) :
    Nonempty (Ear G f 2 (by decide)) := by
  have diff : x≠y := fun eq=> by rw [eq,G.loopless] at edge;cases edge
  let inside : Fin 2→Fin n := ![x,y]
  have once : Function.Injective inside := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [inside,Ne.symm diff]
  refine ⟨⟨a,b,ne,inside,once,?_,(G.symm _ _).trans xa,?_,yb⟩⟩
  · intro i j eq
    fin_cases i
    · exact xOut ⟨j,eq.symm⟩
    exact yOut ⟨j,eq.symm⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [inside]

theorem no_touch {n : Nat} (G : Graph n) (f : Fin 11 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (xOut : x∉Set.range f) (yOut : y∉Set.range f)
    (multi : 2≤(attachments G f x).card) (live : 0<(attachments G f y).card) :
    ¬G.adj x y=true := by
  intro xy
  obtain ⟨a,b,ne,xa,yb⟩ := distinct_labels multi live
  obtain ⟨E⟩ := two_vertices G f xOut yOut xy ne xa yb
  exact avoid (C13CliqueEar.cycle_of_ear G f f.injective clique (by decide) E (by decide) (by decide))

theorem common {n : Nat} (G : Graph n) (f : Fin 11 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    {x y z : Fin n} (xOut : x∉Set.range f) (yOut : y∉Set.range f) (zOut : z∉Set.range f)
    (first : 2≤(attachments G f x).card) (last : 2≤(attachments G f z).card)
    (xy : G.adj x y=true) (yz : G.adj y z=true) : x=z := by
  by_contra distinct
  obtain ⟨a,b,ne,xa,zb⟩ := distinct_labels first (by omega : 0<(attachments G f z).card)
  obtain ⟨E⟩ := ear_three G f (fun i eq=>xOut ⟨i,eq.symm⟩)
    (fun i eq=>yOut ⟨i,eq.symm⟩) (fun i eq=>zOut ⟨i,eq.symm⟩) distinct xy yz ne xa zb
  exact avoid (C13CliqueEar.cycle_of_ear G f f.injective clique (by decide) E (by decide) (by decide))

#print axioms no_touch
#print axioms common
end Erdos556External.C13CliqueElevenAttachments
