module
import all C7OrderThirteenExtremal
import all C13DenseColour

/-! Consume the thirteen-vertex witness required in the bipartite-return
case for C7. The witness must certify its missing-colour cycle on every
seven-vertex restriction. -/
namespace Erdos556External.C7ScarceColourThirteen

open Erdos556 RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def restrict (colour : Erdos556.EdgeColouring 25) (z : Fin 13 ↪ Fin 25) : Erdos556.EdgeColouring 13 :=
  fun u v=>colour (z u) (z v)

def Returns (colour : Erdos556.EdgeColouring 25) (red : Fin 3) (z : Fin 13 ↪ Fin 25) : Prop :=
  ∀ f : Fin 7 ↪ Fin 13, ∃ p : Fin 7 ↪ Fin 7, ∀ i : Fin 7,
    colour (z (f (p i))) (z (f (p (Erdos556.next i))))≠red

private theorem colour_sum (colour : Erdos556.EdgeColouring 13) (symm : ∀ u v,colour u v=colour v u) :
    (colourGraph colour symm 0).edgeCount+
      (colourGraph colour symm 1).edgeCount+
      (colourGraph colour symm 2).edgeCount=78 := by
  let word := (edgePairs 13).map (fun e=>colour e.1 e.2)
  have measure (c : Fin 3) : (colourGraph colour symm c).edgeCount=word.count c := by
    classical
    unfold RamseyC9.Graph.edgeCount word
    rw [List.count_eq_countP,List.countP_map]
    apply List.countP_congr
    intro edge member
    simp [colourGraph,Fin.ne_of_lt (edgePairs_lt_of_mem member)]
  simp_rw [measure]
  have counted := (colourCountFact% RamseyC9.count_colours) word
  exact counted.trans (by simp only [word,List.length_map];decide +kernel)

private theorem relabel_colours : ∀ red a b : Fin 3,red≠a → red≠b → a≠b →
    ([red,a,b] : List (Fin 3)).Perm [0,1,2] := by decide +kernel

private theorem other_colours : ∀ red : Fin 3, ∃ a b : Fin 3,red≠a ∧ red≠b ∧ a≠b :=
  by decide +kernel

private theorem remaining_colour : ∀ red lost a b : Fin 3,red≠lost →
    a≠red→a≠lost→b≠red→b≠lost→a=b := by decide +kernel

theorem from_witness (colour : Erdos556.EdgeColouring 25) (symm : ∀ x y,colour x y=colour y x)
    (red : Fin 3) (z : Fin 13 ↪ Fin 25)
    (few : (colourGraph (restrict colour z) (fun u v=>symm (z u) (z v)) red).edgeCount≤11)
    (returns : Returns colour red z) : MonochromaticCycle 7 colour := by
  classical
  by_contra avoid
  let colouring := restrict colour z
  let symmetric (u v : Fin 13) := symm (z u) (z v)
  let graph (c : Fin 3) := colourGraph colouring symmetric c
  have noCycle (c : Fin 3) : ¬ContainsExact (graph c) 7 := by
    rintro ⟨f,unique,cycle⟩
    exact avoid ⟨z∘f,z.injective.comp unique,c,fun i=>(cycle i).2⟩
  have enoughIndependent (lost : Fin 3) (different : red≠lost) (bip : (graph lost).Bipartite) : False := by
    obtain ⟨part,proper⟩ := bip
    let A := (Finset.univ : Finset (Fin 13)).filter fun x=>part x=true
    let B := (Finset.univ : Finset (Fin 13)).filter fun x=>¬part x=true
    have total : A.card+B.card=13 := by
      simpa [A,B] using Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin 13)))
        (fun x=>part x=true)
    have uniform : ∃ S : Finset (Fin 13),7≤S.card ∧ ∀ x∈S,∀ y∈S,part x=part y := by
      by_cases large : 7≤A.card
      · exact ⟨A,large,fun x hx y hy=>((Finset.mem_filter.mp hx).2 :
          part x=true).trans (Finset.mem_filter.mp hy).2.symm⟩
      refine ⟨B,by omega,?_⟩
      intro x hx y hy
      have hx' : part x≠true := (Finset.mem_filter.mp hx).2
      have hy' : part y≠true := (Finset.mem_filter.mp hy).2
      cases a : part x <;> cases b : part y <;> simp_all
    obtain ⟨S,hS,partSame⟩ := uniform
    let place (i : Fin 7) := (Finset.equivFin S).symm (Fin.castLEEmb hS i)
    let f : Fin 7 ↪ Fin 13 :=
      ⟨fun i=>(place i).val, Subtype.val_injective.comp
        ((Finset.equivFin S).symm.injective.comp (Fin.castLEEmb hS).injective)⟩
    obtain ⟨p,returned⟩ := returns f
    have noLost (i : Fin 7) : colour (z (f (p i))) (z (f (p (Erdos556.next i))))≠lost := by
      intro equal
      have ne : f (p i)≠f (p (Erdos556.next i)) :=
        fun eq=>Erdos556.next_ne (by decide) i (p.injective (f.injective eq))
      have adjacent : (graph lost).Adj (f (p i)) (f (p (Erdos556.next i))) := ⟨ne,equal⟩
      exact proper _ _ adjacent (partSame _ (place _).property _ (place _).property)
    let image : Fin 7 ↪ Fin 25 :=
      ⟨z∘f∘p,z.injective.comp (f.injective.comp p.injective)⟩
    let finalColour := colour (image 0) (image (Erdos556.next 0))
    exact avoid ⟨image,image.injective,finalColour,
      fun i=>remaining_colour _ _ _ _ different (returned i) (noLost i) (returned 0) (noLost 0)⟩
  obtain ⟨a,b,redA,redB,ab⟩ := other_colours red
  have upper (c : Fin 3) (different : red≠c) : (graph c).edgeCount≤33 :=
    C7OrderThirteenExtremal.nonbipartite_cap _ (enoughIndependent c different) (noCycle c)
  have bill : (graph red).edgeCount+(graph a).edgeCount+(graph b).edgeCount=78 := by
    have eq := ((relabel_colours red a b redA redB ab).map (fun c=>(graph c).edgeCount)).sum_eq
    have lineup : (graph red).edgeCount+(graph a).edgeCount+(graph b).edgeCount=
        (graph 0).edgeCount+(graph 1).edgeCount+(graph 2).edgeCount := by
      simpa [Nat.add_assoc] using eq
    exact lineup.trans (colour_sum colouring symmetric)
  have redCap : (graph red).edgeCount≤11 := few
  have capA := upper a redA
  have capB := upper b redB
  omega

#print axioms from_witness
end Erdos556External.C7ScarceColourThirteen
