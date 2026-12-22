module
public meta import Lean.PrivateName
import all Erdos556External.ActualExteriorLowOffsetRoutes
import all Erdos556External.CoupledBicycleAdvance
import Lean

/-! Christian Hissibini, private. Both bipartite paths and standard
bicycle paths can be extended below the target at the adapted offset.
The exterior is kept in full, including the isolated vertices and edges. -/
namespace Erdos556External.OddAdaptivePathAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

macro "adaptiveShortFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.GraphPathComponents name.getId))

private theorem short_path_extension {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+p+5 ≤ 4*δ)
    (degreeFloor:p+3 ≤ δ) (P:Path G.Adj (p+1)) (long:3 ≤ p):Extends P := by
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
  obtain ⟨y,different⟩:=(adaptiveShortFact% Erdos556External.GraphPathComponents.exists_value_ne) (fun y:Y=>y.val.val)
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

theorem «extends» {V : Type u} [Fintype V] {p δ m b : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (large : 87≤m) (offset : 11≤b) (upper : m≤8*b+7)
    (degreeFloor : m+b-4≤δ) (margin : Fintype.card V+4*b≤4*δ+15)
    (order : 4*m-4≤Fintype.card V) (pCap : p≤2*m-2)
    (connected : ∀ S : Set V,S.ncard<25 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 3≤p) : Extends P := by
  classical
  by_cases small : p<25
  · exact short_path_extension G minimum (by omega) (by omega) P long
  by_contra absent
  have components := ActualExteriorLowOffsetRoutes.components_le_two G minimum
    (b := b) (by omega) (by omega) (by omega) connected P (by omega) (by omega) absent
  rcases BicycleLengthBound.path_length_cases G minimum P absent components with all | few <;> omega

#print axioms «extends»

end Erdos556External.OddAdaptivePathAdvance
