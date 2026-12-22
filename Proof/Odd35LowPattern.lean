module
import all Odd35LocalRoute
import all Odd35StockSets
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos556External.Odd35LowPattern
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

abbrev Core (q : Nat) := Fin (q+1)
abbrev Label (q : Nat) := Fin (q+3)
abbrev Edge (q : Nat) := Core q × Core q

def relevant {q : Nat} (h : Nat) (e : Edge q) : Bool :=
  decide (e.1.val+1 < e.2.val ∧
    (e.1.val=h+1 ∨ e.1.val=h+2 ∨ e.2.val=h+1 ∨ e.2.val=h+2))

def available {q : Nat} (h : Nat) : List (Edge q) :=
  (((List.finRange (q+1)).flatMap fun i=>(List.finRange (q+1)).map (i,·))).filter (relevant h)

theorem in_available {q : Nat} (h : Nat) (e : Edge q) (localEdge : relevant h e=true) :
    e∈available h := by
  simp only [available,List.mem_filter,List.mem_flatMap]
  exact ⟨⟨e.1,List.mem_finRange _,List.mem_map.mpr ⟨e.2,List.mem_finRange _,rfl⟩⟩,localEdge⟩

noncomputable def missing {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (h : Nat) : Finset (Edge q) :=
  Finset.univ.filter fun e => relevant h e=true ∧ ¬G.Adj (Q.vertex e.1) (Q.vertex e.2)

private def other {q : Nat} (v : Core q) (e : Edge q) : Core q :=
  if e.1=v then e.2 else e.1

private theorem deficit {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (h : Nat) (v : Core q) :
    contacts Q (Q.vertex v)+((missing G Q h).filter fun e=>e.1=v ∨ e.2=v).card≤q := by
  classical
  let S := ((missing G Q h).filter fun e=>e.1=v ∨ e.2=v)
  let T := (Finset.univ : Finset (Core q)).filter
    (fun w=>w≠v ∧ ¬G.Adj (Q.vertex v) (Q.vertex w))
  let U := (Finset.univ : Finset (Core q)).filter (fun w=>G.Adj (Q.vertex v) (Q.vertex w))
  have order (e : Edge q) (inS : e∈S) : e.1<e.2 := by
    have localEdge := (Finset.mem_filter.mp (Finset.mem_filter.mp inS).1).2.1
    change decide (_ ∧ _)=true at localEdge
    have useful := (of_decide_eq_true localEdge).1
    change e.1.val < e.2.val
    omega
  have mapped (e : Edge q) (inS : e∈S) : other v e∈T := by
    have different := ne_of_lt (order e inS)
    have missingEdge := (Finset.mem_filter.mp (Finset.mem_filter.mp inS).1).2.2
    have incident := (Finset.mem_filter.mp inS).2
    apply Finset.mem_filter.mpr
    rcases incident with left|right
    · exact ⟨Finset.mem_univ _,by simpa [other,left] using
        (show e.2≠v ∧ ¬G.Adj (Q.vertex v) (Q.vertex e.2) from ⟨left ▸ different.symm,left ▸ missingEdge⟩)⟩
    have notLeft : e.1≠v := fun same=>different (same.trans right.symm)
    exact ⟨Finset.mem_univ _,by simpa [other,notLeft] using
      (show e.1≠v ∧ ¬G.Adj (Q.vertex v) (Q.vertex e.1)
        from ⟨notLeft,fun edge=>missingEdge ((right.symm ▸ edge).symm)⟩)⟩
  have once : Set.InjOn (other v) S := by
    intro e inE f inF equal
    have sideE := (Finset.mem_filter.mp inE).2
    have sideF := (Finset.mem_filter.mp inF).2
    have eqE := order e inE
    have eqF := order f inF
    rcases sideE with ee|ee <;> rcases sideF with ff|ff
    · exact Prod.ext (ee.trans ff.symm) (by simpa [other,ee,ff] using equal)
    · have otherF : f.1≠v := fun same=>(ne_of_lt eqF) (same.trans ff.symm)
      have opposite : e.2=f.1 := by simpa [other,ee,otherF] using equal
      exact (lt_asymm eqE (by rwa [opposite,ee,←ff])).elim
    · have otherE : e.1≠v := fun same=>(ne_of_lt eqE) (same.trans ee.symm)
      have opposite : e.1=f.2 := by simpa [other,ff,otherE] using equal
      exact (lt_asymm eqE (by rwa [opposite,ee,←ff])).elim
    have otherE : e.1≠v := fun same=>(ne_of_lt eqE) (same.trans ee.symm)
    have otherF : f.1≠v := fun same=>(ne_of_lt eqF) (same.trans ff.symm)
    exact Prod.ext (by simpa [other,otherE,otherF] using equal) (ee.trans ff.symm)
  have small := Finset.card_le_card_of_injOn (other v) mapped once
  have total : U∪T=(Finset.univ : Finset (Core q)).erase v := by
    ext x
    simp only [U,T,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    constructor
    · rintro (hit|⟨different,_⟩)
      · exact ⟨fun eq=>G.irrefl (eq ▸ hit),trivial⟩
      exact ⟨different,trivial⟩
    rintro ⟨different,_⟩
    exact or_iff_not_imp_left.mpr (fun absent=>⟨different,absent⟩)
  have disjoint : Disjoint U T := Finset.disjoint_left.mpr (fun x a b=>
    (Finset.mem_filter.mp b).2.2 (Finset.mem_filter.mp a).2)
  have bill := Finset.card_union_of_disjoint disjoint
  rw [total,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at bill
  have eq : U.card=contacts Q (Q.vertex v) := (Fintype.card_subtype _).symm
  change _+S.card≤q
  omega

theorem coreBudget {V : Type u} {q : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (h : Nat) (room : h+3≤q) :
    (missing G Q h).card+contacts Q (Q.vertex ⟨h+1,by omega⟩)+
      contacts Q (Q.vertex ⟨h+2,by omega⟩)≤2*q := by
  classical
  let v : Core q := ⟨h+1,by omega⟩
  let w : Core q := ⟨h+2,by omega⟩
  let M := missing G Q h
  let A := M.filter fun e=>e.1=v ∨ e.2=v
  let B := M.filter fun e=>e.1=w ∨ e.2=w
  have cover : M⊆A∪B := by
    intro e mem
    have test := (Finset.mem_filter.mp mem).2.1
    unfold relevant at test
    have key := (of_decide_eq_true test).2
    rcases key with a|b|a|b
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨mem,.inl (Fin.ext a)⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨mem,.inl (Fin.ext b)⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨mem,.inr (Fin.ext a)⟩))
    exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨mem,.inr (Fin.ext b)⟩))
  have sum := (Finset.card_le_card cover).trans (Finset.card_union_le A B)
  have payA := deficit G Q h v
  have payB := deficit G Q h w
  change contacts Q (Q.vertex v)+A.card≤q at payA
  change contacts Q (Q.vertex w)+B.card≤q at payB
  change M.card+contacts Q (Q.vertex v)+contacts Q (Q.vertex w)≤2*q
  omega

#print axioms coreBudget
end Erdos556External.Odd35LowPattern
