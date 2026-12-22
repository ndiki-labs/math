module
import all Odd39TripleFanOrders
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd39TripleFanPhysical

open SimpleGraph Finset Erdos556.OddWindows Odd39TripleFanOrders
open PathDoubleSweep (contacts)
open scoped BigOperators Classical
set_option autoImplicit false
universe u

private noncomputable def missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) : Finset (Fin 16) :=
  open Classical in
  univ.filter fun i=>i≠0 ∧ ¬G.Adj (Q.vertex (code i.val).1) (Q.vertex (code i.val).2)

private theorem code_distinct (i : Fin 16) (ne : i≠0) : (code i.val).1≠(code i.val).2 := by
  fin_cases i <;> first | exact (ne rfl).elim | decide

private theorem embed_missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (i : Fin 16) (hi : i∈missing G Q) : Odd39TripleFanOrders.edge i ∈ (G.comap Q.vertex)ᶜ.edgeFinset := by
  classical
  obtain ⟨ne,no⟩ := (Finset.mem_filter.mp hi).2
  apply mem_edgeFinset.mpr
  change (code i.val).1 ≠ (code i.val).2 ∧ ¬G.Adj (Q.vertex (code i.val).1) (Q.vertex (code i.val).2)
  exact ⟨code_distinct i ne,no⟩

private theorem covers {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (i j : Fin 7) (ne : i≠j) (notEdge : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    blocked (missing G Q) i j := by
  classical
  have separate : i.val+1≠j.val ∧ j.val+1≠i.val := by
    constructor
    · intro e
      let k : Fin 6 := ⟨i.val,by have := j.isLt;omega⟩
      have left : k.castSucc=i := Fin.ext rfl
      have right : k.succ=j := Fin.ext e
      apply notEdge
      rw [←left,←right]
      exact Q.step k
    intro e
    let k : Fin 6 := ⟨j.val,by have := i.isLt;omega⟩
    have left : k.castSucc=j := Fin.ext rfl
    have right : k.succ=i := Fin.ext e
    apply notEdge
    rw [←left,←right]
    exact (Q.step k).symm
  obtain ⟨k,k0,eq⟩ := lookup i j ne separate
  have miss : ¬G.Adj (Q.vertex (code k.val).1) (Q.vertex (code k.val).2) := by
    rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa only [h₁,h₂] using notEdge
    simpa only [h₁,h₂] using (fun bad=>notEdge bad.symm : ¬G.Adj (Q.vertex j) (Q.vertex i))
  exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k0,miss⟩,k0,eq⟩

private theorem degree_eq {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (i : Fin 7) :
    (G.comap Q.vertex).degree i=contacts Q (Q.vertex i) := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  change (J.neighborSet i).toFinset.card=contacts Q (Q.vertex i)
  rw [Set.toFinset_card]
  let transfer : (J.neighborSet i) ≃ {j : Fin 7 // G.Adj (Q.vertex i) (Q.vertex j)} :=
    ⟨fun j=>⟨j.val,j.property⟩,fun j=>⟨j.val,j.property⟩,fun _=>rfl,fun _=>rfl⟩
  exact Fintype.card_congr transfer

private def other (i : Fin 16) : Fin 7 :=
  if (code i.val).1=3 then (code i.val).2 else (code i.val).1

private theorem center_edge (i : Fin 16) (hit : central i=true) : Odd39TripleFanOrders.edge i=s(3,other i) := by
  have data : i≠0 ∧ ((code i.val).1=3 ∨ (code i.val).2=3) := of_decide_eq_true hit
  rcases data.2 with before|after
  · exact Sym2.eq_iff.mpr (Or.inl ⟨before,by simp [other,before]⟩)
  by_cases before : (code i.val).1=3
  · exact Sym2.eq_iff.mpr (Or.inl ⟨before,by simp [other,before]⟩)
  exact Sym2.eq_iff.mpr (Or.inr ⟨by simp [other,before],after⟩)

private theorem size_bound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (rich : 36≤∑ i : Fin 7,contacts Q (Q.vertex i)) : (missing G Q).card≤3 := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  have lower : 36≤∑ i,J.degree i := by
    change 36≤∑ i,(G.comap Q.vertex).degree i
    simpa only [degree_eq] using rich
  have totals : (∑ i,J.degree i)+(∑ i,Jᶜ.degree i)=42 := by
    rw [←Finset.sum_add_distrib]
    have one (i : Fin 7) : J.degree i+Jᶜ.degree i=6 := by
      have max := J.degree_lt_card_verts i
      rw [J.degree_compl]
      simp only [Fintype.card_fin] at max ⊢
      omega
    simp [one]
  have count := Jᶜ.sum_degrees_eq_twice_card_edges
  have map := Finset.card_le_card_of_injOn Odd39TripleFanOrders.edge
    (fun i hi=>embed_missing G Q i hi) edge_injective.injOn
  change (missing G Q).card≤Jᶜ.edgeFinset.card at map
  omega

private theorem central_bound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (rich : 5≤contacts Q (Q.vertex 3)) : fewCentral (missing G Q) := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  have count : Jᶜ.degree 3≤1 := by
    rw [J.degree_compl,degree_eq]
    simp only [Fintype.card_fin]
    omega
  unfold fewCentral
  have map : ((missing G Q).filter fun i=>central i).card≤(Jᶜ.neighborFinset 3).card := by
    apply Finset.card_le_card_of_injOn other
    · intro i hi
      obtain ⟨member,hit⟩ := Finset.mem_filter.mp hi
      apply Jᶜ.mem_neighborFinset 3 (other i) |>.mpr
      have inEdges : s(3,other i)∈ Jᶜ.edgeFinset := by
        rw [←center_edge i hit]
        exact embed_missing G Q i member
      exact mem_edgeFinset.mp inEdges
    intro i hi j hj eq
    apply edge_injective
    rw [center_edge i (Finset.mem_filter.mp hi).2,center_edge j (Finset.mem_filter.mp hj).2,eq]
  rw [Jᶜ.card_neighborFinset_eq_degree] at map
  exact map.trans count

private theorem named {M : Finset (Fin 16)} {x y : Fin 7} {i : Fin 16}
    (h : blocked M x y) (label : Odd39TripleFanOrders.edge i=s(x,y)) : i∈M := by
  obtain ⟨j,mem,_,same⟩ := h
  have eq := edge_injective (label.trans same.symm)
  exact eq.symm ▸ mem

theorem at_least_one_clear (M : Finset (Fin 16)) (small : M.card≤3) :
    ¬(blocked M 1 3 ∧ blocked M 1 4 ∧ blocked M 1 5) ∨
      ¬(blocked M 1 5 ∧ blocked M 2 5 ∧ blocked M 3 5) := by
  by_contra! both
  have hit : ({6,7,8,11} : Finset (Fin 16))⊆M := by
    intro i mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact named both.1.1 (by decide)
    · exact named both.1.2.1 (by decide)
    · exact named both.1.2.2 (by decide)
    exact named both.2.2.1 (by decide)
  have bound := Finset.card_le_card hit
  rw [show ({6,7,8,11} : Finset (Fin 16)).card=4 by decide] at bound
  omega

theorem ready {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (rich : 36≤∑ i : Fin 7,contacts Q (Q.vertex i))
    (center : 5≤contacts Q (Q.vertex 3)) :
    ∃ M : Finset (Fin 16),M.card≤3 ∧ fewCentral M ∧
      (¬(blocked M 1 3 ∧ blocked M 1 4 ∧ blocked M 1 5) ∨
        ¬(blocked M 1 5 ∧ blocked M 2 5 ∧ blocked M 3 5)) ∧
      ∀ x y : Fin 7,x≠y → ¬blocked M x y → G.Adj (Q.vertex x) (Q.vertex y) := by
  refine ⟨missing G Q,size_bound G Q rich,central_bound G Q center,at_least_one_clear _ (size_bound G Q rich),?_⟩
  intro x y different free
  exact Classical.byContradiction fun no=>free (covers G Q x y different no)

theorem total_even {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) :
    ∃ e : Nat, (∑ i : Fin 7,contacts Q (Q.vertex i))=2*e := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  refine ⟨J.edgeFinset.card,?_⟩
  have sum := J.sum_degrees_eq_twice_card_edges
  change (∑ i,(G.comap Q.vertex).degree i)=_ at sum
  simpa only [degree_eq] using sum

#print axioms ready
end Erdos556External.Odd39TripleFanPhysical
