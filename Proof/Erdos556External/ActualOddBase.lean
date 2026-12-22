module
public meta import Lean.PrivateName
import all Erdos556External.GraphBicycles
import all RamseyC9.TriangleFreeExclusion
import Mathlib.Data.Fintype.EquivFin
import Lean

/-! Private candidate, Christian Hissibini. BFG §3.1 and the actual r85 core.
Reuse only the necessary general C9 proofs, whose module hash and exact
types were checked separately. The macro below constructs an identifier;
it adds no rule of inference. All terms require ordinary kernel checking.
No original C9 source is modified. The native bipartite alternative is real.
-/
namespace Erdos556External.ActualOddBase
open SimpleGraph Erdos556.OddWindows
open Erdos556External.ActualCoreComponents Erdos556External.GraphBicycles
open scoped Classical
universe u
set_option autoImplicit false

macro "c9General%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.TriangleFreeExclusion name.getId))

abbrev ShortestCycle {n:Nat} (G:RamseyC9.Graph n) (g:Nat):Type:=
  (c9General% RamseyC9.Graph.ShortestOddCycle) G g

noncomputable def labelled {V:Type u} [Fintype V] (G:SimpleGraph V):
    RamseyC9.Graph (Fintype.card V) where
  Adj i j:=G.Adj ((Fintype.equivFin V).symm i) ((Fintype.equivFin V).symm j)
  symmetric:=fun h=>h.symm
  loopless:=fun _ h=>G.irrefl h

theorem labelled_degree {V:Type u} [Fintype V] (G:SimpleGraph V)
    (v:Fin (Fintype.card V)):
    (labelled G).degreeIn (List.finRange (Fintype.card V)) v=
      TwoPathExtension.degree G.Adj ((Fintype.equivFin V).symm v) := by
  classical
  let e:=Fintype.equivFin V
  let E:{j:Fin (Fintype.card V) // (labelled G).Adj v j} ≃
      {w:V // G.Adj (e.symm v) w}:=
    { toFun:=fun j=>⟨e.symm j.val,j.property⟩
      invFun:=fun w=>⟨e w.val,by simpa only [labelled,e,Equiv.symm_apply_apply] using w.property⟩
      left_inv:=by intro j;apply Subtype.ext;exact e.apply_symm_apply j.val
      right_inv:=by intro w;apply Subtype.ext;exact e.symm_apply_apply w.val }
  have first:=Fintype.card_of_subtype (p:=fun j=>(labelled G).Adj v j)
    ((List.finRange (Fintype.card V)).toFinset.filter (fun j=>(labelled G).Adj v j))
    (by intro j;simp)
  have second:((List.finRange (Fintype.card V)).toFinset.filter (fun j=>(labelled G).Adj v j)).card=
      (labelled G).degreeIn (List.finRange (Fintype.card V)) v:=
    (List.nodup_finRange _).card_eq_countP
  have actual:TwoPathExtension.degree G.Adj (e.symm v)=
      Fintype.card {w:V // G.Adj (e.symm v) w}:=Fintype.card_congr (Equiv.refl _)
  exact (first.trans second).symm.trans ((Fintype.card_congr E).trans actual.symm)

theorem shortest_candidates {n δ g:Nat} (G:RamseyC9.Graph n)
    (minimum:∀v,δ ≤ G.degreeIn (List.finRange n) v) (dense:n+1000 ≤ 4*δ)
    (C:ShortestCycle G g):g=3 ∨ g=5 ∨ g=7 := by
  have lower:=((c9General% RamseyC9.Graph.ShortestOddCycle.lengthGe) C)
  have odd:=((c9General% RamseyC9.Graph.ShortestOddCycle.odd) C)
  have small:g ≤ 7 := by
    by_contra large
    have nine:9 ≤ g:=by omega
    have bound:((δ-2)+2)*g ≤ 2*n:=
      (c9General% RamseyC9.Graph.ShortestOddCycle.degree_le_twice_order) C
        (by omega) (by intro v;have h:=minimum v;omega)
    have restore:δ-2+2=δ:=by omega
    rw [restore] at bound
    have many:=Nat.mul_le_mul_left δ nine
    omega
  omega

noncomputable def of_shortest {V:Type u} [Fintype V] (G:SimpleGraph V) (t:Nat)
    (positive:1 ≤ t) (small:t ≤ 3) (C:ShortestCycle (labelled G) (2*t+1)):
    OddBase G t := by
  let e:=Fintype.equivFin V
  let P:Path G.Adj (2*t+1):=
    { vertex:=fun i=>e.symm (((c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C) i)
      injective:=e.symm.injective.comp ((c9General% RamseyC9.Graph.ShortestOddCycle.injective) C)
      step:=by
        intro i
        have step:=((c9General% RamseyC9.Graph.ShortestOddCycle.rim) C) ⟨i.val,by have h:=i.isLt;omega⟩
        have next:RamseyC9.cycleStep (⟨i.val,by have h:=i.isLt;omega⟩:Fin (2*t+1)) 1=
            ⟨i.val+1,by have h:=i.isLt;omega⟩ := by
          apply Fin.ext
          change (i.val+1)%(2*t+1)=i.val+1
          exact Nat.mod_eq_of_lt (by have h:=i.isLt;omega)
        change G.Adj (e.symm (((c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C) ⟨i.val,by have h:=i.isLt;omega⟩))
          (e.symm (((c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C) (RamseyC9.cycleStep ⟨i.val,by have h:=i.isLt;omega⟩ 1))) at step
        simpa only [next] using step }
  have close:G.Adj (P.vertex ⟨2*t,by omega⟩) (P.vertex ⟨0,by omega⟩) := by
    have edge:=((c9General% RamseyC9.Graph.ShortestOddCycle.rim) C) ⟨2*t,by omega⟩
    have wrap:RamseyC9.cycleStep (⟨2*t,by omega⟩:Fin (2*t+1)) 1=⟨0,by omega⟩ := by
      apply Fin.ext
      exact Nat.mod_self _
    change G.Adj (e.symm (((c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C) ⟨2*t,by omega⟩))
      (e.symm (((c9General% RamseyC9.Graph.ShortestOddCycle.cycle) C) (RamseyC9.cycleStep ⟨2*t,by omega⟩ 1))) at edge
    simpa only [P,wrap] using edge
  refine {positive:=positive,small:=small,path:=P,close:=close,shortest:=?_}
  intro s one R closing
  have cycle:(labelled G).HasCycleLength (2*s+1) := by
    refine ⟨fun i=>e (R.vertex i),e.injective.comp R.injective,?_⟩
    intro i
    change G.Adj (e.symm (e (R.vertex i)))
      (e.symm (e (R.vertex (RamseyC9.cycleStep i 1))))
    simp only [Equiv.symm_apply_apply]
    by_cases before:i.val+1 < 2*s+1
    · have index:RamseyC9.cycleStep i 1=⟨i.val+1,before⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt before
      rw [index]
      exact R.step ⟨i.val,by omega⟩
    · have position:i.val=2*s:=by have h:=i.isLt;omega
      have wrap:RamseyC9.cycleStep i 1=⟨0,by omega⟩ := by
        apply Fin.ext
        change (i.val+1)%(2*s+1)=0
        rw [show i.val+1=2*s+1 by omega,Nat.mod_self]
      rw [wrap,show i=⟨2*s,by omega⟩ from Fin.ext position]
      exact closing
  have bound:=((c9General% RamseyC9.Graph.ShortestOddCycle.shortest) C) (2*s+1) (by omega) (by omega) cycle
  omega

theorem base_or_bipartite {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (dense:Fintype.card V+1000 ≤ 4*δ):
    (∃part:V → Bool,∀x y,G.Adj x y → part x≠part y) ∨
      ∃t:Nat,Nonempty (OddBase G t) := by
  classical
  let e:=Fintype.equivFin V
  by_cases bipartite:(labelled G).Bipartite
  · obtain ⟨part,proper⟩:=bipartite
    left
    refine ⟨fun v=>part (e v),?_⟩
    intro x y edge
    apply proper (e x) (e y)
    simpa only [labelled,e,Equiv.symm_apply_apply] using edge
  · obtain ⟨g,⟨C⟩⟩:=
      (c9General% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) bipartite
    have degree:∀v,δ ≤ (labelled G).degreeIn (List.finRange (Fintype.card V)) v:=by
      intro v
      rw [labelled_degree]
      exact minimum _
    have choices:=shortest_candidates (labelled G) degree dense C
    right
    rcases choices with rfl|rfl|rfl
    · exact ⟨1,⟨of_shortest G 1 (by decide) (by decide) C⟩⟩
    · exact ⟨2,⟨of_shortest G 2 (by decide) (by decide) C⟩⟩
    · exact ⟨3,⟨of_shortest G 3 (by decide) (by decide) C⟩⟩

theorem recruit {m:Nat} (tail:1499 ≤ m)
    (colour:Erdos556.EdgeColouring (8*m+1)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬Erdos556.MonochromaticCycle (2*m+1) colour):
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m ≤
      (RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
    ∃H:InitialHereditaryCore.Core m colour symmetric blue,
      (∃part:{v:Fin (8*m+1) // v∈H.vertices} → Bool,
        ∀x y,(coreGraph H).Adj x y → part x≠part y) ∨
      ∃t:Nat,Nonempty (OddBase (coreGraph H) t) := by
  classical
  obtain ⟨blue,density,H,_⟩:=InitialCoreConnectivity.recruit tail colour symmetric cycleFree
  refine ⟨blue,density,H,?_⟩
  have minimum:∀x,(H.vertices.length+3)/4+250 ≤ TwoPathExtension.degree (coreGraph H).Adj x := by
    intro x
    have same:TwoPathExtension.degree (coreGraph H).Adj x=
        TwoPathExtension.degree
          ((InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
            {v|v∈H.vertices}).Adj x:=Fintype.card_congr (Equiv.refl _)
    rw [same,family_degree _ H.vertices H.distinct x]
    exact H.minimum x.val x.property
  have order:=family_order H.vertices H.distinct
  apply base_or_bipartite (coreGraph H) minimum
  rw [order]
  omega

#check recruit
#print axioms recruit
end Erdos556External.ActualOddBase
