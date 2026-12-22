module
public meta import Lean.PrivateName
import all Odd37SixDetourMissing
import all Odd36SixDetourPlans

namespace Erdos556External.Odd36SixDetourMissing
open SimpleGraph Erdos556.OddWindows Odd39TripleFanOrders Odd36SixDetourPlans
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "priorMissing%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39TripleFanPhysical name.getId))

noncomputable abbrev missing := @Odd37SixDetourMissing.missing

theorem positive {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) :
    0∉missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl

theorem card_exact {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) :
    2*(missing G Q).card+(∑ i : Fin 7,contacts Q (Q.vertex i))=42 := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  have given : (∑ i,J.degree i)=∑ i : Fin 7,contacts Q (Q.vertex i) := by
    exact Finset.sum_congr rfl (fun i _=>(priorMissing% Erdos556External.Odd39TripleFanPhysical.degree_eq) G Q i)
  have totals : (∑ i,J.degree i)+(∑ i,Jᶜ.degree i)=42 := by
    rw [←Finset.sum_add_distrib]
    have one (i : Fin 7) : J.degree i+Jᶜ.degree i=6 := by
      have max := J.degree_lt_card_verts i
      rw [J.degree_compl]
      simp only [Fintype.card_fin] at max ⊢
      omega
    simp [one]
  have count := Jᶜ.sum_degrees_eq_twice_card_edges
  have indexed : (missing G Q).image Odd39TripleFanOrders.edge=Jᶜ.edgeFinset := by
    ext e
    constructor
    · intro inImage
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp inImage
      exact (priorMissing% Erdos556External.Odd39TripleFanPhysical.embed_missing) G Q i hi
    intro fresh
    revert fresh
    refine Sym2.inductionOn e ?_
    intro x y fresh
    have adj : x≠y ∧ ¬G.Adj (Q.vertex x) (Q.vertex y) := by
      exact SimpleGraph.mem_edgeFinset.mp fresh
    obtain ⟨i,inMissing,_,eq⟩ := (priorMissing% Erdos556External.Odd39TripleFanPhysical.covers) G Q x y adj.1 adj.2
    exact Finset.mem_image.mpr ⟨i,inMissing,eq⟩
  have size := Finset.card_image_of_injective (missing G Q) edge_injective
  rw [indexed] at size
  omega

private def other (i : Fin 7) (e : Fin 16) : Fin 7 :=
  if (code e.val).1=i then (code e.val).2 else (code e.val).1

private theorem incident_edge (i : Fin 7) (e : Fin 16) (hit : incidents i e=true) :
    Odd39TripleFanOrders.edge e=s(i,other i e) := by
  have data : (code e.val).1=i ∨ (code e.val).2=i := of_decide_eq_true hit
  rcases data with before|after
  · exact Sym2.eq_iff.mpr (Or.inl ⟨before,by simp [other,before]⟩)
  by_cases before : (code e.val).1=i
  · exact Sym2.eq_iff.mpr (Or.inl ⟨before,by simp [other,before]⟩)
  exact Sym2.eq_iff.mpr (Or.inr ⟨by simp [other,before],after⟩)

theorem deficit {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7) (i : Fin 7) :
    contacts Q (Q.vertex i)+holes (missing G Q) i≤6 := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  have count : Jᶜ.degree i+contacts Q (Q.vertex i)=6 := by
    rw [J.degree_compl]
    have max := J.degree_lt_card_verts i
    have h := (priorMissing% Erdos556External.Odd39TripleFanPhysical.degree_eq) G Q i
    change J.degree i=_ at h
    simp only [Fintype.card_fin] at max ⊢
    omega
  have map : ((missing G Q).filter fun e=>incidents i e).card≤(Jᶜ.neighborFinset i).card := by
    apply Finset.card_le_card_of_injOn (other i)
    · intro e he
      obtain ⟨member,hit⟩ := Finset.mem_filter.mp he
      apply (Jᶜ.mem_neighborFinset i (other i e)).mpr
      have inEdges : s(i,other i e)∈Jᶜ.edgeFinset := by
        rw [←incident_edge i e hit]
        exact (priorMissing% Erdos556External.Odd39TripleFanPhysical.embed_missing) G Q e member
      exact SimpleGraph.mem_edgeFinset.mp inEdges
    intro e he f hf eq
    apply edge_injective
    rw [incident_edge i e (Finset.mem_filter.mp he).2,incident_edge i f (Finset.mem_filter.mp hf).2,eq]
  rw [Jᶜ.card_neighborFinset_eq_degree] at map
  change holes (missing G Q) i≤_ at map
  omega

#print axioms card_exact
#print axioms deficit
end Erdos556External.Odd36SixDetourMissing
