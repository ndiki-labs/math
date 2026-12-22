module
import all C13BipartiteDefects
import all C12ShortCircumference
import all Erdos556External.ActualFamilyEdgeCount
import all Erdos556External.BipartiteGRSReduction
import all Erdos556External.BipartiteBalancedGRSFinal
import all Erdos556External.BipartiteJacksonConsumer
import all Erdos556External.BipartiteJacksonCovering

/-! Christian Hissibini, private. Apply the existing bipartite path bound
to the physical C13 terminal graph, preserving actual vertices and edges. -/
namespace Erdos556External.C13LateTerminalPath

open RamseyC12 Erdos556.OddWindows
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side)
open BipartiteDisconnectedGRS (Part)
open BipartiteGRSReduction (Bound population from_degree_steps)
open BipartiteComponentBudget (bound)
open scoped Classical
set_option autoImplicit false

def actual {m : Nat} (G : Graph m) : SimpleGraph (Fin m) :=
  InitialCoreConnectivity.actualGraph (relation G)

theorem edge_exact {m : Nat} (G : Graph m) : (actual G).edgeFinset.card=G.edgeCount := by
  classical
  let S : Set (Fin m) := {x | x∈List.finRange m}
  let eqv : Fin m ≃ S :=
    ⟨fun x=>⟨x,List.mem_finRange x⟩,Subtype.val,fun _=>rfl,fun x=>Subtype.ext rfl⟩
  let iso : actual G ≃g (actual G).induce S := ⟨eqv,by intro x y;rfl⟩
  have counted := Fintype.card_congr iso.mapEdgeSet
  rw [SimpleGraph.card_edgeSet,SimpleGraph.card_edgeSet] at counted
  have known := ActualFamilyEdgeCount.eq_edgeCountIn (relation G) (List.finRange m) (List.nodup_finRange _)
  rw [(relation G).edgeCountIn_finRange,edge_count G] at known
  exact counted.trans known

private theorem exact_side {m : Nat} (part : Fin m→Bool) (c : Bool) :
    population part c=(side part c).card := by
  let e : Part part c ≃ (side part c : Set (Fin m)) :=
    ⟨fun x=>⟨x,(C13BipartiteDefects.member _ _ _).mpr x.property⟩,
     fun x=>⟨x,(C13BipartiteDefects.member _ _ _).mp x.property⟩,
     fun _=>Subtype.ext rfl,fun _=>Subtype.ext rfl⟩
  have h := Nat.card_congr e
  exact h.trans (by
    change Nat.card (↥(side part c))=(side part c).card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe])

theorem recruit {m : Nat} (G : Graph m) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation G).Adj x y→part x≠part y)
    (order : (side part c).card≤(side part (!c)).card)
    (d : Nat) (positive : 0<d)
    (dense : bound (d : ℚ) ((side part c).card : ℚ) ((side part (!c)).card : ℚ)<G.edgeCount) :
    Nonempty (Path (relation G).Adj (2*d+2)) := by
  classical
  let H := actual G
  by_contra absent
  have cap := from_degree_steps positive
    (BipartiteJacksonConsumer.unbalanced_step positive BipartiteJacksonCovering.covering_cycles)
    (BipartiteBalancedGRSFinal.balanced_step d) H part proper absent
  have hEdge : H.edgeFinset.card=G.edgeCount := edge_exact G
  unfold Bound at cap
  rw [hEdge,exact_side,exact_side] at cap
  change (G.edgeCount : ℚ)≤bound (d : ℚ)
    (min ((side part false).card : ℚ) ((side part true).card : ℚ))
    (max ((side part false).card : ℚ) ((side part true).card : ℚ)) at cap
  by_cases t : c=false
  · subst c
    have le : ((side part false).card : ℚ)≤(side part true).card := by exact_mod_cast order
    rw [min_eq_left le,max_eq_right le] at cap
    exact not_lt_of_ge cap dense
  have yes : c=true := by cases c <;> simp_all
  subst c
  have le : ((side part true).card : ℚ)≤(side part false).card := by exact_mod_cast order
  rw [min_eq_right le,max_eq_left le] at cap
  exact not_lt_of_ge cap dense

theorem interval {m q : Nat} {G : Graph m} (walk : Path (relation G).Adj q)
    (i k : Nat) (fits : i+k<q) :
    Nonempty ((relation G).SimplePath k (walk.vertex ⟨i,by omega⟩) (walk.vertex ⟨i+k,fits⟩)) := by
  let pos (x : Fin (k+1)) : Fin q := ⟨i+x.val,by have h := x.isLt;omega⟩
  refine ⟨⟨walk.vertex ∘ pos,walk.injective.comp ?_,rfl,rfl,?_⟩⟩
  · intro a b same
    have h := congrArg Fin.val same
    apply Fin.ext
    change i+a.val=i+b.val at h
    omega
  intro j
  let loc : Fin (q-1) := ⟨i+j.val,by have h := j.isLt;omega⟩
  have h := walk.step loc
  change (relation G).Adj (walk.vertex (pos j.castSucc)) (walk.vertex (pos j.succ))
  have left : pos j.castSucc=⟨loc.val,by have h:=loc.isLt;omega⟩ := rfl
  have right : pos j.succ=⟨loc.val+1,by have h:=loc.isLt;omega⟩ := Fin.ext (by
    change i+(j.val+1)=(i+j.val)+1
    omega)
  rw [left,right]
  exact h

#print axioms recruit
#print axioms interval
end Erdos556External.C13LateTerminalPath

