module
import all C7HamiltonianThirteen

/-! Physical accounting for a twelve-cycle with one outside vertex.
The outside contacts are disjoint from their five-step shift. -/
namespace Erdos556External.C7RimTwelveBasic

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def cast_pair (p : Edge 12) : Edge 13 := (p.1.castSucc,p.2.castSucc)

def rim12 : List (Edge 13) := (rim : List (Edge 12)).map cast_pair

def outer (a : Fin 12) : Edge 13 := (a.castSucc,Fin.last 12)

def core (G : Graph 13) : Graph 12 := G.induced Fin.castSucc

noncomputable def contacts (G : Graph 13) : Finset (Fin 12) := by
  classical
  exact Finset.univ.filter fun i=>EdgePresent G (outer i)

private theorem split_edges :
    (edgePairs 13).Perm (((edgePairs 12).map cast_pair)++((List.finRange 12).map outer)) := by
  decide +kernel

theorem tally (G : Graph 13) : G.edgeCount=(core G).edgeCount+(contacts G).card := by
  classical
  have count : (G.edgeCount) =
      ((edgePairs 12).map cast_pair ++ (List.finRange 12).map outer).countP
        (fun e=>decide (EdgePresent G e)) :=
    split_edges.countP_eq _
  rw [List.countP_append,List.countP_map,List.countP_map] at count
  have outside : ((List.finRange 12).countP (fun i=>decide (EdgePresent G (outer i))))=(contacts G).card := by
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (List.filter_sublist.nodup (List.nodup_finRange _))]
    congr
    ext i
    simp [contacts,List.mem_filter]
  change G.edgeCount=(core G).edgeCount+
    ((List.finRange 12).countP (fun i=>decide (EdgePresent G (outer i)))) at count
  exact count.trans (congrArg ((core G).edgeCount+·) outside)

def rotate (a : Fin 12) : Fin 13 → Fin 13 :=
  Fin.lastCases (Fin.last 12) (fun i : Fin 12=>(cycleStep a i.val).castSucc)

theorem rotate_inj : ∀ a : Fin 12,Function.Injective (rotate a) := by decide +kernel

theorem rotate_rim : ∀ a i : Fin 12,rotate a ((cycleStep i 1).castSucc)=
    (cycleStep (cycleStep a i.val) 1).castSucc := by decide +kernel

theorem rotate_from : ∀ a i : Fin 12,rotate a i.castSucc=(cycleStep a i.val).castSucc := by decide +kernel

theorem rim_edges (G : Graph 13) (follows : ∀ i,(core G).Adj i (cycleStep i 1)) :
    ∀ e∈rim12,EdgePresent G e := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  exact rim_present (core G) follows p hp

private def contact_cycle (a : Fin 12) : Word 13 :=
  ((List.range 6).map (fun d=>(cycleStep a d).castSucc))++[12]

private theorem checked_contact : ∀ a : Fin 12,
    Seven (contact_cycle a) (outer a :: outer (cycleStep a 5) :: rim12) := by decide +kernel

theorem no_five_shift (G : Graph 13) (follows : ∀ i,(core G).Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 7) (a : Fin 12) (ha : a∈contacts G) :
    cycleStep a 5∉contacts G := by
  classical
  intro shifted
  apply avoid (realise G (checked_contact a) ?_)
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl|rfl|other
  · exact (Finset.mem_filter.mp ha).2
  · exact (Finset.mem_filter.mp shifted).2
  exact rim_edges G follows e other

theorem contact_cap (G : Graph 13) (follows : ∀ i,(core G).Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 7) : (contacts G).card≤6 := by
  classical
  let S := contacts G
  let f (i : Fin 12) := cycleStep i 5
  have apart : Disjoint S (S.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx second
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp second
    exact no_five_shift G follows avoid i hi hx
  have n := Finset.card_le_univ (S∪S.image f)
  have inj : Function.Injective f := by decide +kernel
  rw [Finset.card_union_of_disjoint apart,Finset.card_image_of_injective _ inj,Fintype.card_fin] at n
  change S.card≤6
  omega

#print axioms contact_cap
end Erdos556External.C7RimTwelveBasic
