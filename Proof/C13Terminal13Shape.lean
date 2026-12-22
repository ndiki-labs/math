module
import all C13IndependentSevenKernel

/-! Christian Hissibini, private. The closed thirteen-vertex graph
with seven low-degree vertices has an independent seven-set or a
five-vertex universal set. Every missing cross-edge meets one vertex. -/
namespace Erdos556External.C13Terminal13Shape

open SimpleGraph
open scoped Classical BigOperators
set_option autoImplicit false

def Universal {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ w,v≠w → G.Adj v w

theorem shape {V : Type} [Fintype V] (G : SimpleGraph V) (order : Fintype.card V=13)
    (dense : 53<G.edgeSet.ncard)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (deep : 7≤((Finset.univ : Finset V).filter (fun v=>G.degree v≤6)).card) :
    (∃ I : Finset V,I.card=7 ∧ ∀ x∈I,∀ y∈I,¬G.Adj x y) ∨
      ∃ A : Finset V,A.card=5 ∧ ∀ x∈A,Universal G x := by
  classical
  let B := (Finset.univ : Finset V).filter (fun v=>G.degree v≤6)
  let A := Finset.univ \ B
  have low (v : V) (hv : v∈B) : G.degree v≤6 := (Finset.mem_filter.mp hv).2
  have high (v : V) (hv : v∈A) : 7≤G.degree v := by
    by_contra! small
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have apart (v : V) (hv : v∈A) : v∉B := (Finset.mem_sdiff.mp hv).2
  have union : B∪A=(Finset.univ : Finset V) := by
    ext v
    simp [A]
  have separated : Disjoint B A := Finset.disjoint_left.mpr fun v hb ha=>apart v ha hb
  have mass : B.card+A.card=13 := by
    unfold A
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,order]
    have upper := Finset.card_le_univ B
    rw [order] at upper
    omega
  have ceiling (v : V) : G.degree v≤12 := by
    have h := G.degree_lt_card_verts v
    omega
  have sum : 108≤(∑ v∈B,G.degree v)+(∑ v∈A,G.degree v) := by
    rw [←Finset.sum_union separated,union,G.sum_degrees_eq_twice_card_edges]
    rw [←coe_edgeFinset,Set.ncard_coe_finset] at dense
    omega
  have bBound : (∑ v∈B,G.degree v)≤6*B.card := (Finset.sum_le_sum (fun v hv=>low v hv)).trans_eq (by simp [Nat.mul_comm])
  have aBound : (∑ v∈A,G.degree v)≤12*A.card := (Finset.sum_le_sum (fun v _=>ceiling v)).trans_eq (by simp [Nat.mul_comm])
  have possible : B.card=7 ∨ B.card=8 := by change 7≤B.card at deep;omega
  have universal_from_full (v : V) (cap : G.degree v=12) : Universal G v := by
    intro w ne
    by_contra absent
    have contained : G.neighborFinset v⊆(Finset.univ.erase v).erase w := by
      intro u member
      have edge := (G.mem_neighborFinset v u).mp member
      exact Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ edge),
        Finset.mem_erase.mpr ⟨edge.ne.symm,Finset.mem_univ _⟩⟩
    have count := Finset.card_le_card contained
    rw [G.card_neighborFinset_eq_degree,cap,Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,order] at count
    omega
  rcases possible with seven|eight
  swap
  · refine Or.inr ⟨A,by omega,?_⟩
    intro v mem
    apply universal_from_full
    have leftover : (∑ u∈A.erase v,G.degree u)≤12*(A.card-1) := by
      have ub := Finset.sum_le_sum (s:=A.erase v) (f:=fun u : V=>G.degree u) (g:=fun _=>12)
        (fun u _=>ceiling u)
      simpa [Finset.card_erase_of_mem mem,Nat.mul_comm] using ub
    have split := Finset.sum_erase_add A (fun u : V=>G.degree u) mem
    have atA : A.card=5 := by omega
    have vMax := ceiling v
    have rest : 108≤(∑ u∈B,G.degree u)+(∑ u∈A.erase v,G.degree u)+G.degree v := by omega
    omega
  have six : A.card=6 := by omega
  have highClique (x y : V) (hx : x∈A) (hy : y∈A) (ne : x≠y) : G.Adj x y := by
    by_contra missing
    have a := high x hx
    have b := high y hy
    have c := closed x y ne missing
    omega
  have disjointMissing {x x' y y' : V} (bx : x∈B) (bx' : x'∈B)
      (ay : y∈A) (ay' : y'∈A) (xa : ¬G.Adj x y) (xb : ¬G.Adj x' y') :
      x=x' ∨ y=y' := by
    by_cases xx : x=x'
    · exact Or.inl xx
    by_cases yy : y=y'
    · exact Or.inr yy
    have xToY : x≠y := fun same=>apart y ay (same ▸ bx)
    have xToY' : x'≠y' := fun same=>apart y' ay' (same ▸ bx')
    have first := closed x y xToY xa
    have second := closed x' y' xToY' xb
    have xIn : x'∈B.erase x := Finset.mem_erase.mpr ⟨fun eq=>xx eq.symm,bx'⟩
    have yIn : y'∈A.erase y := Finset.mem_erase.mpr ⟨fun eq=>yy eq.symm,ay'⟩
    have sumB := Finset.sum_erase_add B (fun u : V=>G.degree u) bx
    have sumB' := Finset.sum_erase_add (B.erase x) (fun u : V=>G.degree u) xIn
    have sumA := Finset.sum_erase_add A (fun u : V=>G.degree u) ay
    have sumA' := Finset.sum_erase_add (A.erase y) (fun u : V=>G.degree u) yIn
    have restB : (∑ u∈(B.erase x).erase x',G.degree u)≤6*5 := by
      have cap := Finset.sum_le_sum (s:=(B.erase x).erase x') (f:=fun u : V=>G.degree u) (g:=fun _=>6)
        (fun u h=>low u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
      simpa [Finset.card_erase_of_mem xIn,Finset.card_erase_of_mem bx,seven] using cap
    have restA : (∑ u∈(A.erase y).erase y',G.degree u)≤12*4 := by
      have cap := Finset.sum_le_sum (s:=(A.erase y).erase y') (f:=fun u : V=>G.degree u) (g:=fun _=>12)
        (fun u _=>ceiling u)
      simpa [Finset.card_erase_of_mem yIn,Finset.card_erase_of_mem ay,six] using cap
    omega
  have independent_at_full (u v : V) (ub : u∈B) (vb : v∈B)
      (full : ∀ a∈A,G.Adj u a) : ¬G.Adj u v := by
    intro uv
    have included : insert v A⊆G.neighborFinset u := by
      intro a mem
      exact (G.mem_neighborFinset _ _).mpr ((Finset.mem_insert.mp mem).elim (fun eq=>eq.symm ▸ uv) (full a))
    have size := Finset.card_le_card included
    have outside : v∉A := fun va=>apart v va vb
    rw [Finset.card_insert_of_notMem outside,six,G.card_neighborFinset_eq_degree] at size
    have cap := low u ub
    omega
  by_cases complete : ∀ u∈B,∀ v∈A,G.Adj u v
  · exact Or.inl ⟨B,seven,fun u ub v vb=>independent_at_full u v ub vb (complete u ub)⟩
  push Not at complete
  obtain ⟨x,hx,y,hy,missing⟩ := complete
  by_cases column : ∀ u∈B,∀ v∈A,¬G.Adj u v → v=y
  · refine Or.inr ⟨A.erase y,by rw [Finset.card_erase_of_mem hy,six],?_⟩
    intro v hv w ne
    have info := Finset.mem_erase.mp hv
    by_cases inside : w∈B
    · by_contra absent
      exact info.1 (column w inside v info.2 (fun edge=>absent edge.symm))
    have wA : w∈A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,inside⟩
    exact highClique v w info.2 wA ne
  push Not at column
  obtain ⟨u,hu,v,hv,absent,diff⟩ := column
  have shared : x=u := (disjointMissing hx hu hy hv missing absent).resolve_right diff.symm
  have row (w : V) (hw : w∈B) (ne : w≠x) : ∀ a∈A,G.Adj w a := by
    intro a ha
    by_contra gap
    have one := (disjointMissing hw hx ha hy gap missing).resolve_left ne
    have two := (disjointMissing hw hu ha hv gap absent).resolve_left (fun eq=>ne (eq.trans shared.symm))
    exact diff (two.symm.trans one)
  refine Or.inl ⟨B,seven,?_⟩
  intro a ha b hb edge
  by_cases same : a=x
  · have diff : b≠x := fun eq=>edge.ne (same.trans eq.symm)
    exact independent_at_full b a hb ha (row b hb diff) edge.symm
  exact independent_at_full a b ha hb (row a ha same) edge

#print axioms shape
end Erdos556External.C13Terminal13Shape
