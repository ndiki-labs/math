module
import all Erdos556External.CliqueKernelPaths

/-! Private #556, Christian Hissibini.
r85 C11-STABLES, "Fermeture sur les sommets extérieurs": recruit two
distinct green attachments, the real prescribed-end cut path and its
closing edge. The red independence premise is discharged upstream by
the forest reservoirs; the complete kernel exclusion remains OPEN.
-/
namespace Erdos556External.CliqueKernelExterior
open Erdos556 CommonNeighbourPools Erdos556Splices
set_option autoImplicit false

theorem green_edge_cycle {N m : Nat} (two : 2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (green : Fin 3)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (roomA : m-1≤A.length) (roomB : m≤B.length)
    (apart : ∀ u∈A,∀ v∈B,u≠v)
    (cut : ∀ u∈A,∀ v∈B,colour u v=green)
    (x y : Fin N) (different : x≠y)
    (xOutA : x∉A) (xOutB : x∉B) (yOutA : y∉A) (yOutB : y∉B)
    (xMany : 2≤(neighbours B colour green x).length)
    (yMany : 2≤(neighbours B colour green y).length)
    (edge : colour x y=green) : MonochromaticCycle (2*m+1) colour := by
  obtain ⟨u,hu,_⟩ := ThreeTransitions.chooseFresh (neighbours B colour green x) []
    (bND.filter _) (by simp;omega)
  obtain ⟨v,hv,fresh⟩ := ThreeTransitions.chooseFresh (neighbours B colour green y) [u]
    (bND.filter _) (by simp;omega)
  have uData : u∈B ∧ colour x u=green := by simpa [neighbours] using hu
  have vData : v∈B ∧ colour y v=green := by simpa [neighbours] using hv
  have uv : u≠v := by intro eq;exact fresh (by simp [eq])
  obtain ⟨p,first,last,support⟩ := CliqueKernelPaths.complete_cut_between two colour symmetric green
    B A bND aND roomB roomA (fun b hb a ha => (apart a ha b hb).symm)
    (fun b hb a ha => (symmetric b a).trans (cut a ha b hb))
    u v uData.1 vData.1 uv
  let q : OddWindows.Path (fun a b => colour a b=green) 2 := IndexedPaths.ofList [y,x]
    (show Simple (fun a b => colour a b=green) [y,x] from
      ⟨by simp [Ne.symm different],.cons ((symmetric y x).trans edge) (.single x)⟩) rfl
  have qFirst : q.vertex ⟨0,by decide⟩=y := rfl
  have qLast : q.vertex ⟨1,by decide⟩=x := rfl
  have qIn : ∀ j,q.vertex j=y ∨ q.vertex j=x := by
    intro j
    have member : q.vertex j∈[y,x] := List.getElem_mem _
    simpa using member
  have disjoint : ∀ i j,p.vertex i≠q.vertex j := by
    intro i j eq
    rcases support i with inB|inA
    · rcases qIn j with hy|hx
      · exact yOutB ((eq.trans hy) ▸ inB)
      · exact xOutB ((eq.trans hx) ▸ inB)
    · rcases qIn j with hy|hx
      · exact yOutA ((eq.trans hy) ▸ inA)
      · exact xOutA ((eq.trans hx) ▸ inA)
  have exit : colour (p.vertex ⟨(2*m-1)-1,by omega⟩) (q.vertex ⟨0,by decide⟩)=green := by
    have same : (2*m-1)-1=2*m-2 := by omega
    simp only [same,last,qFirst]
    exact (symmetric v y).trans vData.2
  have enter : colour (q.vertex ⟨2-1,by decide⟩) (p.vertex ⟨0,by omega⟩)=green := by
    rw [qLast,first]
    exact uData.2
  have actual := OddReturn.closePaths colour green (by omega) (by decide) p q disjoint exit enter
  have size : (2*m-1)+2=2*m+1 := by omega
  simpa only [size] using actual

theorem blue_clique {N m : Nat} (two : 2≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3)
    (A B family : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (roomA : m-1≤A.length) (roomB : m≤B.length)
    (apart : ∀ u∈A,∀ v∈B,u≠v)
    (cut : ∀ u∈A,∀ v∈B,colour u v=green)
    (outside : ∀ x∈family,x∉A ∧ x∉B)
    (strong : ∀ x∈family,2≤(neighbours B colour green x).length)
    (noRed : ∀ x∈family,∀ y∈family,x≠y → colour x y≠red)
    (palette : ∀ x∈family,∀ y∈family,x≠y →
      colour x y=red ∨ colour x y=green ∨ colour x y=blue)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ x∈family,∀ y∈family,x≠y → colour x y=blue := by
  intro x hx y hy different
  rcases palette x hx y hy different with redEdge|greenEdge|blueEdge
  · exact False.elim (noRed x hx y hy different redEdge)
  · exact False.elim (cycleFree (green_edge_cycle two colour symmetric green A B aND bND
      roomA roomB apart cut x y different (outside x hx).1 (outside x hx).2
      (outside y hy).1 (outside y hy).2 (strong x hx) (strong y hy) greenEdge))
  · exact blueEdge

#print axioms Erdos556External.CliqueKernelExterior.green_edge_cycle
#print axioms Erdos556External.CliqueKernelExterior.blue_clique
end Erdos556External.CliqueKernelExterior
