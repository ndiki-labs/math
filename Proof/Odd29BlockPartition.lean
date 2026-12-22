module
import all Odd29ContactRoutes

namespace Erdos556External.Odd29BlockPartition
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Odd29ContactRoutes Odd29ContactBlocks
open scoped Classical BigOperators
set_option autoImplicit false
universe u v

noncomputable def block {V : Type u} {p : Nat} (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (W : Fin 4→V) (start width : Nat) : Finset (Fin 4×Fin (p+1)) :=
  Finset.univ.filter (fun u=>start ≤ u.2.val ∧ u.2.val<start+width ∧ G.Adj (W u.1) (P.vertex u.2))

theorem contact_sum {V : Type u} {I : Type v} [Fintype I] {p : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (W : Fin 4→V)
    (start width quota : I→Nat)
    (covers : ∀ i : Fin (p+1),∃ g,start g ≤ i.val ∧ i.val < start g+width g)
    (small : ∀ g,(block G P W (start g) (width g)).card ≤ quota g) :
    (∑ r : Fin 4,contacts P (W r)) ≤ ∑ g,quota g := by
  classical
  let D := (Finset.univ : Finset (Fin 4×Fin (p+1))).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  have covered : D⊆(Finset.univ : Finset I).biUnion (fun g=>block G P W (start g) (width g)) := by
    intro u hit
    obtain ⟨g,left,right⟩ := covers u.2
    apply Finset.mem_biUnion.mpr
    exact ⟨g,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,left,right,(Finset.mem_filter.mp hit).2⟩⟩
  have c : D.card ≤ ∑ g,quota g :=
    (Finset.card_le_card covered).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun g _=>small g)))
  have countExact : D.card=familyContacts P W := (Fintype.card_subtype _).symm
  rw [countExact,(fanFact% Erdos556External.TwoPathExtension.familyContacts_eq)] at c
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,fourSum,Nat.add_assoc] using c

theorem local_bound {V : Type u} {p m width quota : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (S : Roads m) (label : Fin m→V)
    (once : Function.Injective label) (away : ∀ i a,P.vertex i≠label a)
    (physical : ∀ a b,adjacency S.edges a b → G.Adj (label a) (label b))
    (absent : ¬Extends P) (valid : S.Valid width)
    (table : canChoose S.conflict (quota+1) (labels width)=false)
    (start : Nat) : (block G P (label ∘ S.rows) start width).card ≤ quota :=
  window_bound G P (label ∘ S.rows) S.conflict table
    (Odd29ContactRoutes.blocked G P S valid label once away physical absent) start


theorem two_lengths {V : Type u} {p w₁ w₂ k₁ k₂ c₁ c₂ : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (W : Fin 4→V)
    (positive₁ : 0<w₁) (positive₂ : 0<w₂)
    (enough : p+1 ≤ w₁*k₁+w₂*k₂)
    (first : ∀ start,(block G P W start w₁).card ≤ c₁)
    (second : ∀ start,(block G P W start w₂).card ≤ c₂) :
    (∑ r : Fin 4,contacts P (W r)) ≤ k₁*c₁+k₂*c₂ := by
  let I := Sum (Fin k₁) (Fin k₂)
  let start : I→Nat := Sum.elim (fun i=>w₁*i.val) (fun j=>w₁*k₁+w₂*j.val)
  let width : I→Nat := Sum.elim (fun _=>w₁) (fun _=>w₂)
  let quota : I→Nat := Sum.elim (fun _=>c₁) (fun _=>c₂)
  have covers (i : Fin (p+1)) : ∃ g,start g ≤ i.val ∧ i.val < start g+width g := by
    have below := i.isLt
    by_cases left : i.val < w₁*k₁
    · let j : Fin k₁ := ⟨i.val/w₁,(Nat.div_lt_iff_lt_mul positive₁).mpr (by simpa only [Nat.mul_comm k₁ w₁] using left)⟩
      have mass := Nat.mod_add_div i.val w₁
      have rest := Nat.mod_lt i.val positive₁
      refine ⟨.inl j,?_⟩
      change w₁*(i.val/w₁) ≤ i.val ∧ i.val < w₁*(i.val/w₁)+w₁
      omega
    have right : i.val-w₁*k₁ < w₂*k₂ := by omega
    let j : Fin k₂ := ⟨(i.val-w₁*k₁)/w₂,
      (Nat.div_lt_iff_lt_mul positive₂).mpr (by simpa only [Nat.mul_comm k₂ w₂] using right)⟩
    have mass := Nat.mod_add_div (i.val-w₁*k₁) w₂
    have rest := Nat.mod_lt (i.val-w₁*k₁) positive₂
    refine ⟨.inr j,?_⟩
    change w₁*k₁+w₂*((i.val-w₁*k₁)/w₂) ≤ i.val ∧ i.val < w₁*k₁+w₂*((i.val-w₁*k₁)/w₂)+w₂
    omega
  have caps (g : I) : (block G P W (start g) (width g)).card ≤ quota g := by
    cases g with
    | inl i => exact first (w₁*i.val)
    | inr j => exact second (w₁*k₁+w₂*j.val)
  have result := contact_sum G P W start width quota covers caps
  simpa [I,quota,Fintype.sum_sum_type,Nat.mul_comm] using result

#print axioms contact_sum
#print axioms local_bound
end Erdos556External.Odd29BlockPartition
