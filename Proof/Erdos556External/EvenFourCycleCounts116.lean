module
import all Erdos556External.EvenEdgeNeighbourhoods116
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas

/-! Christian Hissibini. Double count directed quadrilateral orders and
ordered two-edge paths in the actual triangle-free graph. -/
namespace Erdos556External.EvenFourCycleCounts116

open SimpleGraph EvenEdgeNeighbourhoods116
open scoped BigOperators Classical
set_option autoImplicit false
universe u

abbrev Cross {V : Type u} (G : SimpleGraph V) (u v : V) :=
  {p : V × V // p.1 ∈ side G u v ∧ p.2 ∈ side G v u ∧ G.Adj p.1 p.2}

abbrev Opposite {V : Type u} (G : SimpleGraph V) :=
  {p : V × V // p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2}

abbrev Common {V : Type u} {G : SimpleGraph V} (p : Opposite G) :=
  {x : V // G.Adj p.val.1 x ∧ G.Adj p.val.2 x}

abbrev DistinctPair (V : Type u) := {p : V × V // p.1 ≠ p.2}

private def distinct_views {W : Type u} : DistinctPair W ≃ (Σ x : W, {y : W // y ≠ x}) where
  toFun p := ⟨p.val.1,⟨p.val.2,p.property.symm⟩⟩
  invFun p := ⟨(p.1,p.2.val),p.2.property.symm⟩
  left_inv := by rintro ⟨⟨x,y⟩,different⟩; rfl
  right_inv := by rintro ⟨x,⟨y,different⟩⟩; rfl

theorem distinct_card (W : Type u) [Fintype W] :
    Nat.card (DistinctPair W) = Fintype.card W * (Fintype.card W-1) := by
  classical
  calc
    _ = Fintype.card (Σ x : W, {y : W // y ≠ x}) := by
      rw [Nat.card_congr distinct_views,Nat.card_eq_fintype_card]
    _ = _ := by
      rw [Fintype.card_sigma]
      simp [Fintype.card_subtype_compl]

private noncomputable def pair_partition {V : Type u} (G : SimpleGraph V) :
    G.Dart ⊕ Opposite G ≃ DistinctPair V := by
  classical
  let forward : G.Dart ⊕ Opposite G → DistinctPair V
    | .inl d => ⟨d.toProd,d.fst_ne_snd⟩
    | .inr p => ⟨p.val,p.property.1⟩
  let back (p : DistinctPair V) : G.Dart ⊕ Opposite G :=
    if edge : G.Adj p.val.1 p.val.2 then .inl ⟨p.val,edge⟩ else .inr ⟨p.val,p.property,edge⟩
  refine ⟨forward,back,?_,?_⟩
  · rintro (d | p)
    · simp [forward,back,d.adj]
    · simp [forward,back,p.property.2]
  · intro p
    by_cases edge : G.Adj p.val.1 p.val.2 <;> simp [forward,back,edge]

theorem opposite_count {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2*G.edgeFinset.card+Nat.card (Opposite G) = Fintype.card V*(Fintype.card V-1) := by
  classical
  have count := Nat.card_congr (pair_partition G)
  rw [distinct_card] at count
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sum,G.dart_card_eq_twice_card_edges] using count

/-- Each oriented edge in the cut has exactly one endpoint order from A to B. -/
noncomputable def cross_equiv_edges {V : Type u} {G : SimpleGraph V}
    (absent : NoTriangle G) {a b : V} (ab : G.Adj a b) :
    Cross G a b ≃ (cut G a b).edgeSet := by
  classical
  let put (p : Cross G a b) : (cut G a b).edgeSet :=
    ⟨s(p.val.1,p.val.2),(mem_edgeSet (cut G a b)).2 ⟨p.property.2.2,.inl ⟨p.property.1,p.property.2.1⟩⟩⟩
  apply Equiv.ofBijective put
  constructor
  · intro p q same
    have ordered : s(p.val.1,p.val.2) = s(q.val.1,q.val.2) := congrArg Subtype.val same
    rcases Sym2.eq_iff.1 ordered with ⟨first,last⟩ | ⟨crossed,_⟩
    · exact Subtype.ext (Prod.ext first last)
    · exact ((Set.disjoint_left.1 (sides_disjoint absent ab) p.property.1)
        (crossed.symm ▸ q.property.2.1)).elim
  · rintro ⟨edge,member⟩
    revert member
    refine Sym2.ind (fun x y => ?_) edge
    intro member
    have inside : (cut G a b).Adj x y := (mem_edgeSet (cut G a b)).1 member
    rcases inside.2 with ⟨xA,yB⟩ | ⟨xB,yA⟩
    · exact ⟨⟨(x,y),xA,yB,inside.1⟩,rfl⟩
    · refine ⟨⟨(y,x),yA,xB,inside.1.symm⟩,Subtype.ext ?_⟩
      exact Sym2.eq_swap

theorem cut_edge_count {V : Type u} {G : SimpleGraph V}
    (absent : NoTriangle G) {a b : V} (ab : G.Adj a b) :
    Nat.card ((cut G a b).edgeSet) = Nat.card (Cross G a b) :=
  Nat.card_congr (cross_equiv_edges absent ab).symm

theorem side_card {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ab : G.Adj a b) : Nat.card (side G a b) = G.degree a - 1 := by
  classical
  have count : Fintype.card (side G a b) = ((G.neighborFinset a).erase b).card :=
    Fintype.card_of_subtype _ (fun v => by simp [side,eq_comm,and_comm])
  rw [Nat.card_eq_fintype_card,count,Finset.card_erase_of_mem ((mem_neighborFinset G a b).2 ab),card_neighborFinset_eq_degree]

/-- The order (u,x,y,v) belongs to the edge (uv) and to the opposite
pair (u,y). These views have exactly the same directed orders. -/
noncomputable def four_views {V : Type u} {G : SimpleGraph V} (absent : NoTriangle G) :
    (Σ d : G.Dart, Cross G d.fst d.snd) ≃ (Σ p : Opposite G, DistinctPair (Common p)) := by
  let toOpposite (q : Σ d : G.Dart, Cross G d.fst d.snd) : Σ p : Opposite G, DistinctPair (Common p) := by
    obtain ⟨⟨⟨u,v⟩,uv⟩,⟨⟨x,y⟩,hx,hy,xy⟩⟩ := q
    let p : Opposite G := ⟨(u,y),hy.2.symm,fun uy => rules_out_triangle absent uv hy.1 uy.symm⟩
    let first : Common p := ⟨x,hx.1,xy.symm⟩
    let second : Common p := ⟨v,uv,hy.1.symm⟩
    exact ⟨p,⟨(first,second),fun eq => hx.2 (congrArg Subtype.val eq)⟩⟩
  let toDart (q : Σ p : Opposite G, DistinctPair (Common p)) : Σ d : G.Dart, Cross G d.fst d.snd := by
    obtain ⟨⟨⟨u,y⟩,uy,_⟩,⟨⟨⟨x,ux,yx⟩,⟨v,uv,yv⟩⟩,different⟩⟩ := q
    exact ⟨⟨(u,v),uv⟩,⟨(x,y),⟨ux,fun same => different (Subtype.ext same)⟩,⟨yv.symm,uy.symm⟩,yx.symm⟩⟩
  refine ⟨toOpposite,toDart,?_,?_⟩
  · rintro ⟨⟨⟨u,v⟩,uv⟩,⟨⟨x,y⟩,hx,hy,xy⟩⟩
    rfl
  · rintro ⟨⟨⟨u,y⟩,uy,noEdge⟩,⟨⟨⟨x,ux,yx⟩,⟨v,uv,yv⟩⟩,different⟩⟩
    rfl

/-- Triangle-freeness puts the endpoints of each two-edge path
among the nonadjacent pairs. Its middle vertex is recorded exactly. -/
noncomputable def wedge_views {V : Type u} {G : SimpleGraph V} (absent : NoTriangle G) :
    (Σ p : Opposite G, Common p) ≃ (Σ v : V, DistinctPair (G.neighborSet v)) := by
  let toMiddle (q : Σ p : Opposite G, Common p) : Σ v : V, DistinctPair (G.neighborSet v) := by
    obtain ⟨⟨⟨x,y⟩,different,_⟩,⟨v,xv,yv⟩⟩ := q
    exact ⟨v,⟨(⟨x,xv.symm⟩,⟨y,yv.symm⟩),fun eq => different (congrArg Subtype.val eq)⟩⟩
  let toOpposite (q : Σ v : V, DistinctPair (G.neighborSet v)) : Σ p : Opposite G, Common p := by
    obtain ⟨v,⟨⟨⟨x,vx⟩,⟨y,vy⟩⟩,different⟩⟩ := q
    let p : Opposite G := ⟨(x,y),fun eq => different (Subtype.ext eq),
      fun edge => rules_out_triangle absent vx edge vy.symm⟩
    exact ⟨p,⟨v,vx.symm,vy.symm⟩⟩
  refine ⟨toMiddle,toOpposite,?_,?_⟩
  · rintro ⟨⟨⟨x,y⟩,different,noEdge⟩,⟨v,xv,yv⟩⟩
    rfl
  · rintro ⟨v,⟨⟨⟨x,vx⟩,⟨y,vy⟩⟩,different⟩⟩
    rfl

theorem four_count {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (absent : NoTriangle G) :
    (∑ d : G.Dart, Nat.card ((cut G d.fst d.snd).edgeSet)) =
      ∑ p : Opposite G, Nat.card (DistinctPair (Common p)) := by
  classical
  simp only [cut_edge_count absent (SimpleGraph.Dart.adj _),Nat.card_eq_fintype_card,← Fintype.card_sigma]
  exact Fintype.card_congr (four_views absent)

theorem wedge_count {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (absent : NoTriangle G) :
    (∑ p : Opposite G, Nat.card (Common p)) =
      ∑ v : V, Nat.card (DistinctPair (G.neighborSet v)) := by
  classical
  simp only [Nat.card_eq_fintype_card,← Fintype.card_sigma]
  exact Fintype.card_congr (wedge_views absent)

private def darts_by_first {V : Type u} (G : SimpleGraph V) :
    G.Dart ≃ (Σ v : V, G.neighborSet v) where
  toFun d := ⟨d.fst,⟨d.snd,d.adj⟩⟩
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv := by rintro ⟨⟨x,y⟩,adjacent⟩; rfl
  right_inv := by rintro ⟨x,⟨y,adjacent⟩⟩; rfl

/-- Both ends of an edge carry weight when the local inequality is summed
over the directed edges. The weight of a vertex is its actual degree. -/
theorem endpoint_weights {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℚ) :
    (∑ d : G.Dart, (f d.fst+f d.snd)) = 2*∑ v : V, (G.degree v : ℚ)*f v := by
  classical
  have fstWeight : (∑ d : G.Dart, f d.fst) = ∑ v : V, (G.degree v : ℚ)*f v := by
    calc
      _ = ∑ p : (Σ v : V, G.neighborSet v), f p.1 :=
        Fintype.sum_equiv (darts_by_first G) _ _ (fun _ => rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_neighborSet_eq_degree]
  let reverse : G.Dart ≃ G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  have sndWeight : (∑ d : G.Dart, f d.snd) = ∑ d : G.Dart, f d.fst :=
    Fintype.sum_equiv reverse _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib,sndWeight,fstWeight,two_mul]

#check cut_edge_count
#check opposite_count
#check four_count
#check wedge_count
#check endpoint_weights
#print axioms cut_edge_count
#print axioms opposite_count
#print axioms four_count
#print axioms wedge_count
#print axioms endpoint_weights

end Erdos556External.EvenFourCycleCounts116
