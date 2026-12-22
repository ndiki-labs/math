module
import all C13UniversalForest
import all C13FiniteEmbeddingFill
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. An isolated edge and two further
edges on the eight other vertices give a Hamilton order through
the five universal vertices. -/
namespace Erdos556External.C13UniversalForestSelect

open SimpleGraph C13Terminal13Shape
open scoped Classical
set_option autoImplicit false

abbrev Rim {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ vertices : Fin 13 ↪ V,∀ i,G.Adj (vertices i) (vertices (i+1))

set_option maxHeartbeats 1500000 in
theorem isolated_edge {V W : Type} [Fintype W] {G : SimpleGraph V} (H : SimpleGraph W)
    (size : Fintype.card W=8) (A : Fin 5 ↪ V) (embed : W ↪ V)
    (disjoint : ∀ i w,A i≠embed w) (full : ∀ i,Universal G (A i))
    (edges : ∀ x y,H.Adj x y→G.Adj (embed x) (embed y))
    (a b : W) (ab : H.Adj a b) (enough : 3≤H.edgeFinset.card)
    (discrete : ∀ x y,H.Adj x y → s(x,y)≠s(a,b) → x≠a ∧ x≠b ∧ y≠a ∧ y≠b) : Rim G := by
  classical
  let E := H.edgeFinset.erase (s(a,b))
  have atLeast : 1<E.card := by
    unfold E
    rw [Finset.card_erase_of_mem (mem_edgeFinset.mpr ab)]
    omega
  obtain ⟨p,pIn,q,qIn,different⟩ := Finset.one_lt_card.mp atLeast
  obtain ⟨⟨u,v⟩,uv⟩ := Quot.exists_rep p
  obtain ⟨⟨x,y⟩,xy⟩ := Quot.exists_rep q
  change s(u,v)=p at uv
  change s(x,y)=q at xy
  obtain ⟨uvOff,uvMem⟩ := Finset.mem_erase.mp pIn
  obtain ⟨xyOff,xyMem⟩ := Finset.mem_erase.mp qIn
  rw [←uv] at uvOff uvMem different
  rw [←xy] at xyOff xyMem different
  have first := mem_edgeFinset.mp uvMem
  have second := mem_edgeFinset.mp xyMem
  obtain ⟨ua,ub,va,vb⟩ := discrete u v first uvOff
  obtain ⟨xa,xb,ya,yb⟩ := discrete x y second xyOff
  have common (r s t : W) (rs : H.Adj r s) (st : H.Adj s t) (rt : r≠t)
      (ra : r≠a) (rb : r≠b) (sa : s≠a) (sb : s≠b) (ta : t≠a) (tb : t≠b) : Rim G := by
    have abNe := ab.ne
    have rsNe := rs.ne
    have stNe := st.ne
    let sequence (i : Fin 5) : W := (#[a,b,r,s,t] : Array W)[i.val]'(by simpa using i.isLt)
    have one : Function.Injective sequence := by
      intro i j same
      fin_cases i <;> fin_cases j <;> simp_all [sequence,ne_comm]
    obtain ⟨f,positions⟩ := C13FiniteEmbeddingFill.extend size (by decide : 5≤8) ⟨sequence,one⟩
    have at0 : f 0=a := positions 0
    have at1 : f 1=b := positions 1
    have at2 : f 2=r := positions 2
    have at3 : f 3=s := positions 3
    have at4 : f 4=t := positions 4
    exact C13UniversalForest.rim A (f.trans embed) (fun i j=>disjoint i (f j)) full true
      (by change G.Adj (embed (f 0)) (embed (f 1));rw [at0,at1];exact edges _ _ ab)
      (by change G.Adj (embed (f 2)) (embed (f 3));rw [at2,at3];exact edges _ _ rs)
      (by change G.Adj (embed (f 3)) (embed (f 4));rw [at3,at4];exact edges _ _ st)
  by_cases ux : u=x
  · have neq : v≠y := fun eq=>different (Sym2.eq_iff.mpr (Or.inl ⟨ux,eq⟩))
    have uy : H.Adj u y := ux.symm ▸ second
    exact common v u y first.symm uy neq va vb ua ub ya yb
  by_cases uy : u=y
  · have neq : v≠x := fun eq=>different (Sym2.eq_iff.mpr (Or.inr ⟨uy,eq⟩))
    have xu : H.Adj x u := uy.symm ▸ second
    exact common v u x first.symm xu.symm neq va vb ua ub xa xb
  by_cases vx : v=x
  · have vy : H.Adj v y := vx.symm ▸ second
    exact common u v y first vy uy ua ub va vb ya yb
  by_cases vy : v=y
  · have xv : H.Adj x v := vy.symm ▸ second
    exact common u v x first xv.symm ux ua ub va vb xa xb
  have abNe := ab.ne
  have uvNe := first.ne
  have xyNe := second.ne
  let sequence (i : Fin 6) : W := (#[a,b,u,v,x,y] : Array W)[i.val]'(by simpa using i.isLt)
  have one : Function.Injective sequence := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [sequence,ne_comm]
  obtain ⟨f,positions⟩ := C13FiniteEmbeddingFill.extend size (by decide : 6≤8) ⟨sequence,one⟩
  have at0 : f 0=a := positions 0
  have at1 : f 1=b := positions 1
  have at2 : f 2=u := positions 2
  have at3 : f 3=v := positions 3
  have at4 : f 4=x := positions 4
  have at5 : f 5=y := positions 5
  exact C13UniversalForest.rim A (f.trans embed) (fun i j=>disjoint i (f j)) full false
    (by change G.Adj (embed (f 0)) (embed (f 1));rw [at0,at1];exact edges _ _ ab)
    (by change G.Adj (embed (f 2)) (embed (f 3));rw [at2,at3];exact edges _ _ first)
    (by change G.Adj (embed (f 4)) (embed (f 5));rw [at4,at5];exact edges _ _ second)

#print axioms isolated_edge
end Erdos556External.C13UniversalForestSelect
