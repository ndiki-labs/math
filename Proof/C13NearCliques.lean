module
import all C13BalancedPreparation
import all C13NearCutExterior
import all Erdos556External.CliqueKernelClosure

/-! Christian Hissibini, private. Close the two-clique branch when
both cliques have ten to twelve vertices and the permitted missing
green edges meet a single vertex with two green neighbours. -/
namespace Erdos556External.C13NearCliques

open Erdos556 CliqueKernelClosure C13NearCutExterior
set_option autoImplicit false

theorem cycle {N : Nat} (many : 49≤N)
    (colour : EdgeColouring N) (symm : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (e : Fin N) (L R : List (Fin N))
    (lND : (e::L).Nodup) (rND : R.Nodup) (apart : ∀ x∈e::L,∀ y∈R,x≠y)
    (lSize : 10≤(e::L).length ∧ (e::L).length≤12) (rSize : 10≤R.length ∧ R.length≤12)
    (lClique : ∀ x∈e::L,∀ y∈e::L,x≠y → colour x y=blue)
    (rClique : ∀ x∈R,∀ y∈R,x≠y → colour x y=blue)
    (cut : ∀ x∈L,∀ y∈R,colour x y=green)
    (reps : ∃ v∈R,∃ w∈R,v≠w ∧ colour e v=green ∧ colour e w=green) :
    MonochromaticCycle 13 colour := by
  classical
  by_contra avoid
  let G := RamseyC9.colourGraph colour symm green
  have nd := List.nodup_cons.mp lND
  have away : e∉R := fun he=>apart e (List.mem_cons_self ..) e he rfl
  have different (x : Fin N) (hx : x∈L) (y : Fin N) (hy : y∈R) : x≠y :=
    apart x (List.mem_cons_of_mem _ hx) y hy
  obtain ⟨v,hv,w,hw,ne,ev,ew⟩ := reps
  have links : ∃ v∈R,∃ w∈R,v≠w ∧ G.Adj e v ∧ G.Adj e w :=
    ⟨v,hv,w,hw,ne,⟨fun eq=>away (eq.symm ▸ hv),ev⟩,⟨fun eq=>away (eq.symm ▸ hw),ew⟩⟩
  have enoughL : 6≤L.length := by simp only [List.length_cons] at lSize;omega
  obtain ⟨onL,onR,cross⟩ := C13NearCliqueCutPaths.actual_routes G e L R nd.2 rND nd.1 away
    enoughL (by omega) different (fun x hx y hy=>⟨different x hx y hy,cut x hx y hy⟩) links
  let A := e::L
  have exteriorSides := sides colour symm green A R cross avoid
  obtain ⟨P⟩ := C13BalancedPreparation.recruit_with_routes (m:=6) (by decide) many
    colour symm red green blue rg rb gb A R lND rND apart
    (by change 8≤(e::L).length;omega) (by change 20≤2*(e::L).length;omega) lSize.2
    (by omega) (by omega) rSize.2 lClique rClique exteriorSides avoid
  have palette (c : Fin 3) : c=red ∨ c=green ∨ c=blue := colour_palette red green blue c rg rb gb
  rcases P.large with largeX|largeY
  · obtain ⟨W⟩ := weak_recruit colour symm red green blue palette A R rND onR avoid P largeX
    exact contradiction_from_prepared (by decide) colour symm red green blue gb palette A R P W largeX avoid
  have swapped : Within G R A := by
    intro x hx y hy diff
    obtain ⟨p⟩ := onL x hx y hy diff
    exact ⟨⟨p.val,fun i=>(p.property i).symm⟩⟩
  let Q := P.swap
  obtain ⟨W⟩ := weak_recruit colour symm red green blue palette R A lND swapped avoid Q largeY
  exact contradiction_from_prepared (by decide) colour symm red green blue gb palette R A Q W largeY avoid

#print axioms cycle
end Erdos556External.C13NearCliques
