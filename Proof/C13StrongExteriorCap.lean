module
import all C13ExteriorCliqueCap

/-! Christian Hissibini, private. Bound the strong green-contact class
from the actual asymmetric partition and its original blue clique. -/
namespace Erdos556External.C13StrongExteriorCap

open Erdos556 CommonNeighbourPools C13AsymmetricExterior C13NearCutExterior
set_option autoImplicit false

theorem bound (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B U : List (Fin 49)) (P : Partition colour red green A B U)
    (clean : List (Fin 49)) (nd : clean.Nodup) (room : 7≤clean.length) (sub : clean⊆A)
    (bND : B.Nodup) (bSize : 11≤B.length ∧ B.length≤12)
    (apart : ∀ x∈A,∀ y∈B,x≠y) (cut : ∀ x∈clean,∀ y∈B,colour x y=green)
    (firstStock : ∀ x∈A,2≤(neighbours B colour green x).length)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (outside : ∀ x∈U,x∉A ∧ x∉B)
    (blueCap : ∀ x∈U,(neighbours B colour blue x).length≤1)
    (avoid : ¬MonochromaticCycle 13 colour) :
    (P.S.filter (fun x=>decide (2≤(neighbours (A++P.T) colour green x).length))).length≤9 := by
  classical
  let X := A++P.T
  let V := P.S.filter (fun x=>decide (2≤(neighbours X colour green x).length))
  have vData (x : Fin 49) : x∈V ↔ x∈P.S ∧ 2≤(neighbours X colour green x).length := by simp [V]
  have disjoint (x : Fin 49) (hx : x∈X) (y : Fin 49) (hy : y∈B) : x≠y := by
    rcases List.mem_append.mp hx with inside|t
    · exact apart x inside y hy
    exact fun eq=>(outside x (P.tInside t)).2 (eq.symm ▸ hy)
  have deg (x : Fin 49) (hx : x∈X) : 2≤(neighbours B colour green x).length := by
    rcases List.mem_append.mp hx with a|t
    · exact firstStock x a
    exact (show 2≤B.length-4 by omega).trans (P.greenT x t)
  obtain ⟨cross,within⟩ := C13ExtendedGreenCut.paths colour symm green clean X B nd bND
    room (by omega) (fun _ hx=>List.mem_append_left _ (sub hx)) disjoint cut deg
  have separate (x : Fin 49) (hx : x∈P.S) : x∉X ∧ x∉B := by
    have out := outside x (P.sInside hx)
    exact ⟨fun mem=>(List.mem_append.mp mem).elim out.1 (P.apartST x hx),out.2⟩
  have noGreen (x : Fin 49) (hx : x∈V) : ∀ y∈B,colour x y≠green := by
    obtain ⟨xS,strong⟩ := (vData x).mp hx
    have out := separate x xS
    rcases sides colour symm green X B cross avoid x out.1 out.2 with noX|noB
    · have zero := CliqueForestRedPools.no_green_count colour green X x noX
      omega
    exact noB
  have clique (x : Fin 49) (hx : x∈V) (y : Fin 49) (hy : y∈V) (ne : x≠y) : colour x y=blue := by
    obtain ⟨xS,xStock⟩ := (vData x).mp hx
    obtain ⟨yS,yStock⟩ := (vData y).mp hy
    have xOut := separate x xS
    have yOut := separate y yS
    have noGreen := strong_not_green colour symm green B X P.aAndTND within avoid
      ne ⟨xOut.2,xOut.1⟩ ⟨yOut.2,yOut.1⟩ xStock yStock
    exact ((CliqueKernelClosure.colour_palette red green blue (colour x y) rg rb gb).resolve_left
      (P.noRedS x xS y yS ne)).resolve_left noGreen
  exact C13ExteriorCliqueCap.bound colour symm red green blue rg rb gb B V bND (P.sND.filter _) bSize
    bClique clique (fun x hx=>(separate x ((vData x).mp hx).1).2) noGreen
    (fun x hx=>blueCap x (P.sInside ((vData x).mp hx).1)) avoid

#print axioms bound
end Erdos556External.C13StrongExteriorCap
