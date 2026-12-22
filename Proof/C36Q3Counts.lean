module
public meta import Lean.PrivateName
import all C36Q3Windows

namespace Erdos556External.C36Q3Counts
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open Odd29BlockPartition Odd29ContactRoutes Odd29ContactBlocks C36Q3WindowData C36Q3Windows
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

noncomputable def fulls {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) :
    Finset (Fin (p+1)) := Finset.univ.filter (Full G P Q)

theorem mem_fulls {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (i : Fin (p+1)) : i∈fulls G P Q ↔ Full G P Q i := by simp [fulls]

macro "c36Q3WinFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C36Q3Windows name.getId))

private theorem has_conflict (mode : Fin 4) (d : Fin 4) :
    ∃ i j : Fin 4,(roads mode).conflict i j (d.val+1)=true := by fin_cases mode <;> fin_cases d <;> decide +kernel

theorem spread {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (mode : Fin 4)
    (edges : ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j)) :
    ∀ a∈fulls G P Q,∀ b∈fulls G P Q,a≠b → a.val+5≤b.val ∨ b.val+5≤a.val := by
  have gap (a b : Fin (p+1)) (ha : Full G P Q a) (hb : Full G P Q b) (lt : a.val<b.val) : a.val+5≤b.val := by
    by_contra! close
    let d : Fin 4 := ⟨b.val-a.val-1,by omega⟩
    obtain ⟨i,j,no⟩ := has_conflict mode d
    have eq : d.val+1=b.val-a.val := by dsimp [d];omega
    rw [eq] at no
    exact (c36Q3WinFact% Erdos556External.C36Q3Windows.block_forbidden) G P Q apart absent mode edges
      i j a b lt (by omega) no ⟨ha i,hb j⟩
  intro a ha b hb distinct
  have fullA := (mem_fulls G P Q a).1 ha
  have fullB := (mem_fulls G P Q b).1 hb
  have ne : a.val≠b.val := fun eq=>distinct (Fin.ext eq)
  by_cases ab : a.val<b.val
  · exact Or.inl (gap a b fullA fullB ab)
  exact Or.inr (gap b a fullB fullA (by omega))

/-- The column partition charges three per width-five window, plus one per full
window or isolated exceptional window. The clique has no exceptional windows. -/
theorem counts {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (mode : Fin 4)
    (edges : ∀ i j,adjacency (roads mode).edges i j → G.Adj (Q.vertex i) (Q.vertex j)) :
    let k := (p+5)/5
    let cost := ∑ r : Fin 4,contacts P (Q.vertex r)
    cost≤4*k ∧ cost≤3*k+(fulls G P Q).card+(if mode=3 then 0 else (k+1)/2) := by
  classical
  let k := (p+5)/5
  let first (b : Fin k) := 5*b.val
  have covers (i : Fin (p+1)) : ∃ b : Fin k,first b ≤ i.val ∧ i.val < first b+5 := by
    have lim := i.isLt
    refine ⟨⟨i.val/5,by dsimp [k];omega⟩,?_⟩
    dsimp [first]
    omega
  let marked (b : Fin k) := ∃ i : Fin (p+1),first b ≤ i.val ∧ i.val < first b+5 ∧ Full G P Q i
  let high := (Finset.univ : Finset (Fin k)).filter marked
  let exceptional (b : Fin k) := (block G P Q.vertex (first b) 5).card=4 ∧ ¬marked b
  let rare := (Finset.univ : Finset (Fin k)).filter exceptional
  have cap (b : Fin k) : (block G P Q.vertex (first b) 5).card≤4 :=
    cap_window G P Q apart absent mode edges (first b)
  have every := contact_sum G P Q.vertex first (fun _=>5) (fun _=>4) covers cap
  have coarse : (∑ r : Fin 4,contacts P (Q.vertex r))≤4*k := by
    simpa [Nat.mul_comm] using every
  have marking (b : Fin k) (h : b∈high) := (Finset.mem_filter.mp h).2
  let column (b : ↥high) : Fin (p+1) := Classical.choose (marking b.val b.property)
  have belongs (b : ↥high) : first b.val≤(column b).val ∧ (column b).val<first b.val+5 ∧
      Full G P Q (column b) := Classical.choose_spec (marking b.val b.property)
  let embed (b : ↥high) : ↥(fulls G P Q) := ⟨column b,(mem_fulls G P Q _).2 (belongs b).2.2⟩
  have unique : Function.Injective embed := by
    intro a b equal
    have same := congrArg (fun i : ↥(fulls G P Q)=>i.val.val) equal
    change (column a).val=(column b).val at same
    have left := (belongs a).1
    have left' := (belongs a).2.1
    have right := (belongs b).1
    have right' := (belongs b).2.1
    dsimp only [first] at left left' right right'
    exact Subtype.ext (Fin.ext (by omega))
  have countFull : high.card≤(fulls G P Q).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective embed unique
  have sides {b : Fin k} (h : b∈rare) :
      mode≠3 ∧ ∃ (i j : Fin (p+1)) (a b' : Fin 4),i.val=first b ∧ j.val=first b+4 ∧ a≠b' ∧
        G.Adj (Q.vertex a) (P.vertex i) ∧ G.Adj (Q.vertex b') (P.vertex i) ∧
        G.Adj (Q.vertex a) (P.vertex j) ∧ G.Adj (Q.vertex b') (P.vertex j) := by
    obtain ⟨four,missing⟩ := (Finset.mem_filter.mp h).2
    exact (full_or_ends G P Q apart absent mode edges (first b) four).resolve_left missing
  have noConsecutive (a b : Fin k) (ha : a∈rare) (hb : b∈rare) (near : a.val+1=b.val) : False := by
    obtain ⟨_,i,j,r,s,_,ij,different,_,_,rj,sj⟩ := sides ha
    obtain ⟨_,u,v,c,d,uv,_,_,cu,_,_,_⟩ := sides hb
    have step : j.val+1=u.val := by dsimp [first] at ij uv;omega
    exact not_adjacent_heavy G P Q apart absent mode edges j u step r s c different rj sj cu
  have countRare : rare.card≤(if mode=3 then 0 else (k+1)/2) := by
    by_cases all : mode=3
    · have none : rare=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hit=>(sides hit).1 all
      simp [all,none]
    let half (b : ↥rare) : Fin ((k+1)/2) := ⟨b.val.val/2,by have lim:=b.val.isLt;omega⟩
    have once : Function.Injective half := by
      intro a b eq
      have same := congrArg Fin.val eq
      change a.val.val/2=b.val.val/2 at same
      by_contra different
      have apart : a.val.val≠b.val.val := fun eq=>different (Subtype.ext (Fin.ext eq))
      by_cases ab : a.val.val<b.val.val
      · exact noConsecutive a.val b.val a.property b.property (by omega)
      exact noConsecutive b.val a.val b.property a.property (by omega)
    have count := Fintype.card_le_of_injective half once
    simpa [all] using count
  let quota (b : Fin k) : Nat := 3+(if b∈high then 1 else 0)+(if b∈rare then 1 else 0)
  have quotaBound (b : Fin k) : (block G P Q.vertex (first b) 5).card≤quota b := by
    by_cases yesHigh : b∈high
    · have bound := cap b
      simp [quota,yesHigh]
      omega
    by_cases four : (block G P Q.vertex (first b) 5).card=4
    · have markedNot : ¬marked b := fun hit=>yesHigh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)
      have yesRare : b∈rare := Finset.mem_filter.mpr ⟨Finset.mem_univ _,four,markedNot⟩
      simp [quota,yesHigh,yesRare,four]
    have bound := cap b
    dsimp [quota]
    rw [if_neg yesHigh]
    omega
  have counted := contact_sum G P Q.vertex first (fun _=>5) quota covers quotaBound
  have sumFlag (S : Finset (Fin k)) : (∑ b : Fin k,if b∈S then 1 else 0)=S.card := by
    rw [←Finset.sum_filter]
    have filter : ((Finset.univ : Finset (Fin k)).filter fun i=>i∈S)=S := by ext i;simp
    rw [filter]
    simp
  simp only [quota,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul,sumFlag] at counted
  change (∑ r : Fin 4,contacts P (Q.vertex r))≤4*k ∧
    (∑ r : Fin 4,contacts P (Q.vertex r))≤3*k+(fulls G P Q).card+(if mode=3 then 0 else (k+1)/2)
  exact ⟨coarse,by omega⟩

#print axioms spread
#print axioms counts
end Erdos556External.C36Q3Counts
