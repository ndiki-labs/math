module
import all C7FiveCodes
import all C7TriangleFree
namespace Erdos556External.C7FiveStep
open C7ThetaTrace C7ThetaRules C7TriangleGap C7TriangleRows C7TriangleFree
open C7FiveCodes C7TrianglePaths
open C12ShortCircumference (relation)
open C12RostaFrame C12RostaRed
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 28000
open scoped Classical
variable {n δ : Nat} {G : RamseyC12.Graph n} {r : Rim G 5}
variable {i j k l : Fin 5} {x y z : Fin n}

theorem near (r : Rim G 5) (h : Near i j) : (relation G).Adj (r.vertices i) (r.vertices j) := by
  rcases h with h|h
  · subst j
    exact r.follows _ _ rfl
  subst i
  exact (relation G).symmetric (r.follows _ _ rfl)

theorem axis (h : i∈touches r x) : (relation G).Adj (r.vertices i) x := (touches_iff _ _ _).mp h

variable (bd : Floor (relation G) δ)
include bd

theorem separate (di : i≠j) (a : i∈touches r x) (b : j∈touches r x) : Far i j :=
  ⟨di,fun h=>noTri bd (tri (near r h) (axis a) (axis b))⟩

theorem edge_free (link : (relation G).Adj x y) (a : i∈touches r x) (b : i∈touches r y) : False :=
  noTri bd (tri (axis a) (axis b) link)

theorem ban (ox : outside r x) (oy : outside r y) (link : (relation G).Adj x y)
    (a : i∈touches r x) (b : j∈touches r y) (h : Near i j) : False := by
  obtain ⟨u,v,w,distinct,iu,uv,vw,wj⟩ := long _ _ h
  unfold outside at ox oy
  have once := distinct.map r.vertices.injective
  change [r.vertices i,r.vertices u,r.vertices v,r.vertices w,r.vertices j].Nodup at once
  refine path4 bd _ _ _ _ _ _ _ ?_ (near r iu) (axis a) (near r uv) (near r vw)
    (near r wj) (axis b) ((relation G).symmetric link)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,
    and_true,ox,oy,(ne link).symm] at once ⊢
  exact once

theorem ban_two (ox : outside r x) (oy : outside r y) (oz : outside r z) (diff : x≠z)
    (xy : (relation G).Adj x y) (zy : (relation G).Adj z y)
    (a : i∈touches r x) (b : j∈touches r z) (h : Far i j) : False := by
  obtain ⟨u,v,distinct,iu,uv,vj⟩ := short _ _ h
  unfold outside at oz
  unfold outside at ox oy
  have once := distinct.map r.vertices.injective
  change [r.vertices i,r.vertices u,r.vertices v,r.vertices j].Nodup at once
  refine path4 bd _ _ _ _ _ _ _ ?_ (near r iu) (axis a) (near r uv) (near r vj)
    (axis b) zy ((relation G).symmetric xy)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,not_false_eq_true,
    and_true,ox,oy,oz,(ne xy).symm,ne zy,diff.symm] at once ⊢
  exact once

theorem blank (ox : outside r x) (oy : outside r y) (link : (relation G).Adj x y)
    (many : 2≤(touches r x).card) : (touches r y).card=0 := by
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp (show 1<(touches r x).card by omega)
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro k h
  rcases cover i j k (separate bd d hi hj) with rfl|rfl|p|p
  · exact edge_free bd link hi h
  · exact edge_free bd link hj h
  · exact ban bd ox oy link hi h p
  exact ban bd ox oy link hj h p

theorem same (ox : outside r x) (oy : outside r y) (oz : outside r z)
    (xy : (relation G).Adj x y) (zy : (relation G).Adj z y)
    (first : 2≤(touches r x).card) (second : 2≤(touches r z).card) : x=z := by
  by_contra diff
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp (show 1<(touches r x).card by omega)
  obtain ⟨k,hk,l,hl,e⟩ := Finset.one_lt_card.mp (show 1<(touches r z).card by omega)
  rcases bridge i j k l (separate bd d hi hj) (separate bd e hk hl) with p|p|p|p
  · exact ban_two bd ox oy oz diff xy zy hi hk p
  · exact ban_two bd ox oy oz diff xy zy hi hl p
  · exact ban_two bd ox oy oz diff xy zy hj hk p
  exact ban_two bd ox oy oz diff xy zy hj hl p

theorem partner (r : Rim G 5) (x : Fin n) : ∃ y,outside r y ∧ (relation G).Adj x y := by
  by_contra! miss
  have sub : row (relation G) x ⊆ Finset.univ.map r.vertices := by
    intro y hy
    by_contra away
    have out : outside r y := fun i e=>away (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,e⟩)
    exact miss _ out (mem_row.mp hy)
  have lim := Finset.card_le_card sub
  rw [row_size,Finset.card_map,Finset.card_univ,Fintype.card_fin] at lim
  have := bd.stock
  have := bd.minimum x
  omega

#print axioms partner
#print axioms same
#print axioms blank
end Erdos556External.C7FiveStep
