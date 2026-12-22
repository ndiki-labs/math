module
import all Odd36FiveDetourPlans
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd36FiveDetourMissing

open SimpleGraph Finset Erdos556.OddWindows Odd36FiveDetourPlans
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

def blocked (M : Finset (Fin 11)) (x y : Fin 6) : Prop :=
  ∃ k∈M,k≠0 ∧ Odd36FiveDetourPlans.edge k=s(x,y)

noncomputable def missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6) : Finset (Fin 11) :=
  open Classical in
  univ.filter fun i=>i≠0 ∧ ¬G.Adj (Q.vertex (code i.val).1) (Q.vertex (code i.val).2)

private theorem code_distinct (i : Fin 11) (ne : i≠0) : (code i.val).1≠(code i.val).2 := by
  fin_cases i <;> first | exact (ne rfl).elim | decide

private theorem embed_missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (i : Fin 11) (hi : i∈missing G Q) : Odd36FiveDetourPlans.edge i ∈ (G.comap Q.vertex)ᶜ.edgeFinset := by
  classical
  obtain ⟨ne,no⟩ := (Finset.mem_filter.mp hi).2
  apply mem_edgeFinset.mpr
  change (code i.val).1 ≠ (code i.val).2 ∧ ¬G.Adj (Q.vertex (code i.val).1) (Q.vertex (code i.val).2)
  exact ⟨code_distinct i ne,no⟩

private theorem covers {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (i j : Fin 6) (ne : i≠j) (notEdge : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    blocked (missing G Q) i j := by
  classical
  have separate : i.val+1≠j.val ∧ j.val+1≠i.val := by
    constructor
    · intro e
      let k : Fin 5 := ⟨i.val,by have := j.isLt;omega⟩
      have left : k.castSucc=i := Fin.ext rfl
      have right : k.succ=j := Fin.ext e
      apply notEdge
      rw [←left,←right]
      exact Q.step k
    intro e
    let k : Fin 5 := ⟨j.val,by have := i.isLt;omega⟩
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

private theorem degree_eq {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6) (i : Fin 6) :
    (G.comap Q.vertex).degree i=contacts Q (Q.vertex i) := by
  classical
  let J : SimpleGraph (Fin 6) := G.comap Q.vertex
  change (J.neighborSet i).toFinset.card=contacts Q (Q.vertex i)
  rw [Set.toFinset_card]
  let transfer : (J.neighborSet i) ≃ {j : Fin 6 // G.Adj (Q.vertex i) (Q.vertex j)} :=
    ⟨fun j=>⟨j.val,j.property⟩,fun j=>⟨j.val,j.property⟩,fun _=>rfl,fun _=>rfl⟩
  exact Fintype.card_congr transfer

theorem card_bound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6) :
    2*(missing G Q).card+(∑ i : Fin 6,contacts Q (Q.vertex i))≤30 := by
  classical
  let J : SimpleGraph (Fin 6) := G.comap Q.vertex
  have given : (∑ i,J.degree i)=∑ i : Fin 6,contacts Q (Q.vertex i) := by
    exact Finset.sum_congr rfl (fun i _=>degree_eq G Q i)
  have totals : (∑ i,J.degree i)+(∑ i,Jᶜ.degree i)=30 := by
    rw [←Finset.sum_add_distrib]
    have one (i : Fin 6) : J.degree i+Jᶜ.degree i=5 := by
      have max := J.degree_lt_card_verts i
      rw [J.degree_compl]
      simp only [Fintype.card_fin] at max ⊢
      omega
    simp [one]
  have count := Jᶜ.sum_degrees_eq_twice_card_edges
  have map := Finset.card_le_card_of_injOn Odd36FiveDetourPlans.edge
    (fun i hi=>embed_missing G Q i hi)
    edge_injective.injOn
  change (missing G Q).card≤Jᶜ.edgeFinset.card at map
  omega

theorem physical {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    {e : Fin 11} (free : e∉missing G Q) {x y : Fin 6} (ne : x≠y)
    (eq : Odd36FiveDetourPlans.edge e=s(x,y)) : G.Adj (Q.vertex x) (Q.vertex y) := by
  by_contra absent
  obtain ⟨k,mem,_,label⟩ := covers G Q x y ne absent
  have same := edge_injective (eq.trans label.symm)
  exact free (same.symm ▸ mem)


theorem core {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (D : Plan) (free : ∀ e∈D.need,e∉missing G Q) {x y : Fin 6} (ne : x≠y)
    (cert : coreAllowed D x y) : G.Adj (Q.vertex x) (Q.vertex y) := by
  have consecutive (a b : Fin 6) (next : a.val+1=b.val) : G.Adj (Q.vertex a) (Q.vertex b) := by
    let k : Fin 5 := ⟨a.val,by have := b.isLt;omega⟩
    have first : k.castSucc=a := Fin.ext rfl
    have last : k.succ=b := Fin.ext next
    rw [←first,←last]
    exact Q.step k
  rcases cert with next|prior|⟨e,needed,same⟩
  · exact consecutive _ _ next
  · exact (consecutive _ _ prior).symm
  exact physical G Q (free e needed) ne same

theorem complete {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6)
    (empty : (missing G Q).card=0) (i j : Fin 6) (different : i≠j) :
    G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  by_contra absent
  obtain ⟨k,mem,_,_⟩ := covers G Q i j different absent
  have positive := Finset.card_pos.mpr ⟨k,mem⟩
  omega

#print axioms card_bound
#print axioms core
end Erdos556External.Odd36FiveDetourMissing
