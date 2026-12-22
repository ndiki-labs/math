module
public meta import Lean.PrivateName
import all Erdos556External.BicycleLengthBound
import Lean

/-! Private candidate support for the actual coupled ramp, Christian Hissibini.
Only the necessary quantitative adaptation is made: degree>=324, margin80.
All76 physical routes and the full exterior graph are kept. Unchecked until
local compilation; no separate scientific admission planned. -/
namespace Erdos556External.ModeratePathComponents
open Erdos556.OddWindows
open PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false
macro "componentFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.GraphPathComponents name.getId))

theorem short_path_extension {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+80 ≤ 4*δ)
    (degreeFloor:324 ≤ δ) (P:Path G.Adj (p+1)) (long:3 ≤ p) (short:p < 75):Extends P := by
  classical
  have m0:=minimum (P.vertex ⟨0,by omega⟩)
  have m3:=minimum (P.vertex ⟨3,by omega⟩)
  have d0:=degree_split P (P.vertex ⟨0,by omega⟩)
  have d3:=degree_split P (P.vertex ⟨3,by omega⟩)
  have c0:=contacts_bound P (P.vertex ⟨0,by omega⟩)
  have c3:=contacts_bound P (P.vertex ⟨3,by omega⟩)
  have many0:2 ≤ outsideContacts P (P.vertex ⟨0,by omega⟩):=by omega
  have many3:2 ≤ outsideContacts P (P.vertex ⟨3,by omega⟩):=by omega
  let X:={x:Outside P // G.Adj (P.vertex ⟨0,by omega⟩) x.val}
  let Y:={y:Outside P // G.Adj (P.vertex ⟨3,by omega⟩) y.val}
  obtain ⟨x⟩:Nonempty X:=Fintype.card_pos_iff.mp (by change 0 < outsideContacts P (P.vertex ⟨0,by omega⟩);omega)
  obtain ⟨y,different⟩:=(componentFact% Erdos556External.GraphPathComponents.exists_value_ne) (fun y:Y=>y.val.val)
    (by intro a b same;exact Subtype.ext (Subtype.ext same)) (by exact many3) x.val.val
  have dx:=minimum x.val.val
  have dy:=minimum y.val.val
  have d1:=minimum (P.vertex ⟨1,by omega⟩)
  have d2:=minimum (P.vertex ⟨2,by omega⟩)
  apply PathExtension.extend_from_four_degrees (edge:=G.Adj) (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
    P 0 (by omega) x.val.val y.val.val (Ne.symm different) x.val.property y.val.property x.property y.property.symm
  change Fintype.card V+p+5 ≤ degree G.Adj x.val.val+degree G.Adj (P.vertex ⟨1,by omega⟩)+
    degree G.Adj (P.vertex ⟨2,by omega⟩)+degree G.Adj y.val.val
  omega

theorem components_le_two {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v)
    (dense:Fintype.card V+80 ≤ 4*δ) (degreeFloor:324 ≤ δ)
    (connected:∀S:Set V,S.ncard < 76 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (absent:¬Extends P):
    ∀v:Outside P,Nat.card {w:Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w} ≤ 2 := by
  classical
  by_cases big:495 ≤ p
  · exact GraphPathComponents.outside_components_le_two G minimum (by omega) connected P big absent
  by_cases small:p < 75
  · exact False.elim (absent (short_path_extension G minimum dense degreeFloor P long small))
  apply (componentFact% Erdos556External.GraphPathComponents.matching_components)
    (GraphPathComponents.outsideGraph G P)
  intro center left right first last
  by_contra different
  have e1:G.Adj center.val left.val:=first
  have e2:G.Adj center.val right.val:=last
  have values:left.val≠right.val:=fun same=>different (Subtype.ext same)
  let initial:Path G.Adj 3:=Erdos556.IndexedPaths.ofList [left.val,center.val,right.val]
    ⟨by simp [List.nodup_cons,e1.ne',values,e2.ne],.cons e1.symm (.cons e2 (.single _))⟩ rfl
  have apartInitial:∀i j,P.vertex i≠initial.vertex j := by
    intro i j
    fin_cases j
    · exact left.property i
    · exact center.property i
    · exact right.property i
  obtain ⟨q,two,Q,apart,maximal⟩:=LongestOutsidePath.exists_longest P initial apartInitial
  let x:=Q.vertex ⟨0,by omega⟩
  have sparse:=BicycleLengthBound.contacts_sparse G P absent x (fun i=>apart i ⟨0,by omega⟩)
  have exterior:=PathMaximality.outside_endpoint_bound (fun _ _ e=>e.symm) P Q apart maximal
  change outsideContacts P x ≤ q+1 at exterior
  have split:=degree_split P x
  have min:=minimum x
  have longQ:75 ≤ q:=by omega
  exact absent ((componentFact% Erdos556External.GraphPathComponents.two_long_paths_extension)
    G minimum (by omega) connected P Q apart (by omega) longQ)

#check components_le_two
#print axioms components_le_two
end Erdos556External.ModeratePathComponents

