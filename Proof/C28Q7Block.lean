module
import all C28Q7BlockTable
import all Odd32FanCarriers

namespace Erdos556External.C28Q7Block
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
universe u

theorem bound {V : Type u} (G : SimpleGraph V)
    (P : Path G.Adj 24) (W : Fin 4→V) (mirror : Bool)
    (restricted : ∀ (a b : Fin 4) (i j : Fin 24),i.val < j.val →
      C28Q7BlockTable.Forbidden mirror a b (j.val-i.val) →
      ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j))) :
    (∑ r : Fin 4,contacts P (W r))≤20 := by
  classical
  let D := (Finset.univ : Finset (Fin 4×Fin 24)).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  let buckets := 4
  let group (u : Fin 4×Fin 24) : Fin buckets := ⟨u.2.val/6,by
    dsimp only [buckets]
    have := u.2.isLt
    omega⟩
  let inGroup (g : Fin buckets) := D.filter (fun a=>group a=g)
  let place (a : Fin 4×Fin 24) : C28Q7BlockTable.Label :=
    ⟨a.1,⟨a.2.val%6,Nat.mod_lt _ (by decide)⟩⟩
  have fibre (g : Fin buckets) : (inGroup g).card≤5 := by
    have inside {a} (member : a∈inGroup g) : a.2.val/6=g.val :=
      congrArg Fin.val (Finset.mem_filter.mp member).2
    have hasEdge {a} (member : a∈inGroup g) : G.Adj (W a.1) (P.vertex a.2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
    have placeOnce : Set.InjOn place (↑(inGroup g) : Set (Fin 4×Fin 24)) := by
      intro a ha b hb eq
      have same : a.1=b.1 := congrArg (fun z : C28Q7BlockTable.Label=>z.1) eq
      have index : a.2.val%6=b.2.val%6 := congrArg (fun x=>x.2.val) eq
      have ia := inside ha
      have ib := inside hb
      exact Prod.ext same (Fin.ext (by omega))
    have reverse (a b : Fin 4) (g : Nat)
        (test : C28Q7BlockTable.Forbidden mirror a b g) :
        C28Q7BlockTable.Forbidden mirror b a g := by
      unfold C28Q7BlockTable.Forbidden C28Q7BlockTable.arm C28Q7BlockTable.allowedTwo at *
      cases mirror <;> (try simp only [Bool.false_eq_true,ite_false,ite_true] at *) <;> tauto
    have pairs (a b : Fin 4×Fin 24) (ha : a∈inGroup g) (hb : b∈inGroup g) :
        C28Q7BlockTable.near mirror (place a) (place b)=true := by
      have ia := inside ha
      have ib := inside hb
      unfold C28Q7BlockTable.near
      apply decide_eq_true
      intro bad
      change C28Q7BlockTable.Forbidden mirror a.1 b.1
        ((a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)) at bad
      rcases lt_trichotomy a.2.val b.2.val with earlier|same|later
      · rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=b.2.val-a.2.val by omega] at bad
        exact restricted _ _ _ _ earlier bad ⟨hasEdge ha,hasEdge hb⟩
      · rw [same] at bad
        simp [C28Q7BlockTable.Forbidden] at bad
      rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=a.2.val-b.2.val by omega] at bad
      exact restricted _ _ _ _ later (reverse _ _ _ bad) ⟨hasEdge hb,hasEdge ha⟩
    have cap := C28Q7BlockTable.bound mirror ((inGroup g).image place) (fun x hx y hy _=>by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact pairs a b ha hb)
    rwa [Finset.card_image_of_injOn placeOnce] at cap
  have count : D.card≤5*buckets := by
    have partition : D.card=∑ g : Fin buckets,(inGroup g).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [partition]
    calc
      _≤∑ _ : Fin buckets,5 := Finset.sum_le_sum (fun g _=>fibre g)
      _=5*buckets := by simp [Nat.mul_comm]
  have countExact : D.card=familyContacts P W := (Fintype.card_subtype _).symm
  rw [countExact,(fanFact% Erdos556External.TwoPathExtension.familyContacts_eq)] at count
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,buckets,fourSum,Nat.add_assoc] using count

#print axioms bound
end Erdos556External.C28Q7Block
