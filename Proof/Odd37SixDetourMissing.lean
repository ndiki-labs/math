module
public meta import Lean.PrivateName
import all Odd39TripleFanPhysical

namespace Erdos556External.Odd37SixDetourMissing

open SimpleGraph Erdos556.OddWindows Odd39TripleFanOrders
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "sixMissing%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39TripleFanPhysical name.getId))

noncomputable def missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) : Finset (Fin 16) :=
  (sixMissing% Erdos556External.Odd39TripleFanPhysical.missing) G Q

theorem card_bound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) :
    2*(missing G Q).card+(∑ i : Fin 7,contacts Q (Q.vertex i))≤42 := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  have given : (∑ i,J.degree i)=∑ i : Fin 7,contacts Q (Q.vertex i) := by
    exact Finset.sum_congr rfl (fun i _=>(sixMissing% Erdos556External.Odd39TripleFanPhysical.degree_eq) G Q i)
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
    (fun i hi=>(sixMissing% Erdos556External.Odd39TripleFanPhysical.embed_missing) G Q i hi)
    edge_injective.injOn
  change (missing G Q).card≤Jᶜ.edgeFinset.card at map
  omega

theorem physical {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    {e : Fin 16} (free : e∉missing G Q) {x y : Fin 7} (ne : x≠y)
    (eq : Odd39TripleFanOrders.edge e=s(x,y)) : G.Adj (Q.vertex x) (Q.vertex y) := by
  by_contra absent
  obtain ⟨k,mem,_,label⟩ := (sixMissing% Erdos556External.Odd39TripleFanPhysical.covers) G Q x y ne absent
  have same := edge_injective (eq.trans label.symm)
  exact free (same.symm ▸ mem)

theorem offCenter {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (full : ∀ i : Fin 7,i≠3 → G.Adj (Q.vertex 3) (Q.vertex i))
    (e : Fin 16) (mem : e∈missing G Q) : central e=false := by
  apply Bool.eq_false_of_not_eq_true
  intro hit
  have proper : e≠0 ∧ ((code e.val).1=3 ∨ (code e.val).2=3) := of_decide_eq_true hit
  have ne := (sixMissing% Erdos556External.Odd39TripleFanPhysical.code_distinct) e proper.1
  have absent : ¬G.Adj (Q.vertex (code e.val).1) (Q.vertex (code e.val).2) :=
    (Finset.mem_filter.mp mem).2.2
  rcases proper.2 with first|last
  · exact absent (first.symm ▸ full _ (fun eq=>ne (first.trans eq.symm)))
  exact absent ((last.symm ▸ full _ (fun eq=>ne (eq.trans last.symm))).symm)

theorem overlap_bound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (one : 6∈missing G Q) (two : 13∈missing G Q) : contacts Q (Q.vertex 3)≤4 := by
  classical
  have absent1 : ¬G.Adj (Q.vertex 3) (Q.vertex 1) := fun e=>(Finset.mem_filter.mp one).2.2 e.symm
  have absent5 : ¬G.Adj (Q.vertex 3) (Q.vertex 5) := (Finset.mem_filter.mp two).2.2
  let S := (Finset.univ : Finset (Fin 7)).filter (fun i=>G.Adj (Q.vertex 3) (Q.vertex i))
  have subset : S⊆({0,2,4,6}:Finset (Fin 7)) := by
    intro i hi
    have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    have edge := (Finset.mem_filter.mp hi).2
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · decide
    · exact (absent1 edge).elim
    · decide
    · exact (G.irrefl edge).elim
    · decide
    · exact (absent5 edge).elim
    decide
  have cap := Finset.card_le_card subset
  change S.card≤4 at cap
  exact (show S.card=contacts Q (Q.vertex 3) from (Fintype.card_subtype _).symm) ▸ cap

#print axioms card_bound
#print axioms physical
#print axioms overlap_bound
end Erdos556External.Odd37SixDetourMissing
