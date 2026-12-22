module
import all Erdos556External.TriangleEvenCycle116
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.RichShortNoLoop
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Even47DetourIncidence
open scoped Classical
universe u
set_option autoImplicit false

theorem extend {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (long : 3≤p) (enough : p+2≤δ)
    (budget : Fintype.card V+p+5≤4*δ) : Extends P := by
  classical
  have m0:=minimum (P.vertex ⟨0,by omega⟩)
  have m3:=minimum (P.vertex ⟨3,by omega⟩)
  have d0:=degree_split P (P.vertex ⟨0,by omega⟩)
  have d3:=degree_split P (P.vertex ⟨3,by omega⟩)
  have c0:=contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) P ⟨0,by omega⟩
  have c3:=contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) P ⟨3,by omega⟩
  have many0 : 2≤outsideContacts P (P.vertex ⟨0,by omega⟩):=by omega
  have many3 : 2≤outsideContacts P (P.vertex ⟨3,by omega⟩):=by omega
  let X:={x : Outside P // G.Adj (P.vertex ⟨0,by omega⟩) x.val}
  let Y:={y : Outside P // G.Adj (P.vertex ⟨3,by omega⟩) y.val}
  obtain ⟨x⟩ : Nonempty X:=Fintype.card_pos_iff.mp (by
    change 0<outsideContacts P (P.vertex ⟨0,by omega⟩)
    omega)
  obtain ⟨y,different⟩:=(componentFact% Erdos556External.GraphPathComponents.exists_value_ne)
    (fun y : Y=>y.val.val) (by intro a b same;exact Subtype.ext (Subtype.ext same))
    (by exact many3) x.val.val
  have dx:=minimum x.val.val
  have dy:=minimum y.val.val
  have d1:=minimum (P.vertex ⟨1,by omega⟩)
  have d2:=minimum (P.vertex ⟨2,by omega⟩)
  apply PathExtension.extend_from_four_degrees (edge:=G.Adj)
    (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) P 0 (by omega)
    x.val.val y.val.val (Ne.symm different) x.val.property y.val.property x.property y.property.symm
  change Fintype.card V+p+5≤degree G.Adj x.val.val+degree G.Adj (P.vertex ⟨1,by omega⟩)+
    degree G.Adj (P.vertex ⟨2,by omega⟩)+degree G.Adj y.val.val
  omega

#print axioms extend
end Erdos556External.RichShortNoLoop
