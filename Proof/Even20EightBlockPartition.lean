module
import all Even20EightContactRoutes

namespace Erdos556External.Even20EightBlockPartition
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even20EightContactRoutes Even20EightContactBlocks
open scoped Classical BigOperators
set_option autoImplicit false
universe u v

noncomputable def block {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin 8→V) (start width : Nat) : Finset (Fin 8×Fin (p+1)) :=
  Finset.univ.filter (fun u=>start ≤ u.2.val ∧ u.2.val<start+width ∧ G.Adj (W u.1) (P.vertex u.2))

theorem contact_sum {V : Type u} {I : Type v} [Fintype I] {p : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (W : Fin 8→V)
    (start width quota : I→Nat)
    (covers : ∀ i : Fin (p+1),∃ g,start g ≤ i.val ∧ i.val < start g+width g)
    (small : ∀ g,(block G P W (start g) (width g)).card ≤ quota g) :
    (∑ r : Fin 8,contacts P (W r)) ≤ ∑ g,quota g := by
  classical
  let D := (Finset.univ : Finset (Fin 8×Fin (p+1))).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  have covered : D⊆(Finset.univ : Finset I).biUnion (fun g=>block G P W (start g) (width g)) := by
    intro u hit
    obtain ⟨g,left,right⟩ := covers u.2
    apply Finset.mem_biUnion.mpr
    exact ⟨g,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,left,right,(Finset.mem_filter.mp hit).2⟩⟩
  have c : D.card ≤ ∑ g,quota g :=
    (Finset.card_le_card covered).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun g _=>small g)))
  let C := {z : Fin 8×Fin (p+1) // G.Adj (W z.1) (P.vertex z.2)}
  let E := Σ r : Fin 8,{j : Fin (p+1) // G.Adj (W r) (P.vertex j)}
  let equivalence : C ≃ E :=
    ⟨fun x=>⟨x.val.1,⟨x.val.2,x.property⟩⟩,fun x=>⟨(x.1,x.2.val),x.2.property⟩,
      by rintro ⟨⟨_,_⟩,_⟩;rfl,by rintro ⟨_,⟨_,_⟩⟩;rfl⟩
  have count : D.card=Fintype.card C := (Fintype.card_subtype _).symm
  rw [count,Fintype.card_congr equivalence] at c
  dsimp only [E] at c
  rwa [Fintype.card_sigma] at c

theorem local_bound {V : Type u} {p m width quota : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (S : Roads m) (label : Fin m→V)
    (once : Function.Injective label) (away : ∀ i a,P.vertex i≠label a)
    (physical : ∀ a b,adjacency S.edges a b → G.Adj (label a) (label b))
    (absent : ¬Extends P) (valid : S.Valid width)
    (table : canChoose S.conflict (quota+1) (labels width)=false)
    (start : Nat) : (block G P (label ∘ S.rows) start width).card ≤ quota :=
  window_bound G P (label ∘ S.rows) S.conflict table
    (Even20EightContactRoutes.blocked G P S valid label once away physical absent) start


#print axioms contact_sum
#print axioms local_bound
end Erdos556External.Even20EightBlockPartition
