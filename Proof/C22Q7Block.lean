module
import all C22Q7BlockTable
import all Odd32FanCarriers

namespace Erdos556External.C22Q7Block
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u

theorem bound {V : Type u} (G : SimpleGraph V)
    (P : Path G.Adj 20) (W : Fin 4→V) (mirror : Bool)
    (restricted : ∀ (a b : Fin 4) (i j : Fin 20),i.val < j.val →
      C22Q7BlockTable.Forbidden mirror a b (j.val-i.val) →
      ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j))) :
    (∑ r : Fin 4,contacts P (W r))≤16 := by
  classical
  let D := (Finset.univ : Finset (Fin 4×Fin 20)).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  let buckets := 4
  let group (u : Fin 4×Fin 20) : Fin buckets := ⟨u.2.val/6,by
    dsimp only [buckets]
    have := u.2.isLt
    omega⟩
  let inGroup (g : Fin buckets) := D.filter (fun a=>group a=g)
  let place (a : Fin 4×Fin 20) : C22Q7BlockTable.Label :=
    ⟨a.1,⟨a.2.val%6,Nat.mod_lt _ (by decide)⟩⟩
  have fibre (g : Fin buckets) : (inGroup g).card≤4 := by
    have inside {a} (member : a∈inGroup g) : a.2.val/6=g.val :=
      congrArg Fin.val (Finset.mem_filter.mp member).2
    have hasEdge {a} (member : a∈inGroup g) : G.Adj (W a.1) (P.vertex a.2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
    have placeOnce : Set.InjOn place (↑(inGroup g) : Set (Fin 4×Fin 20)) := by
      intro a ha b hb eq
      have same : a.1=b.1 := congrArg (fun z : C22Q7BlockTable.Label=>z.1) eq
      have index : a.2.val%6=b.2.val%6 := congrArg (fun x=>x.2.val) eq
      have ia := inside ha
      have ib := inside hb
      exact Prod.ext same (Fin.ext (by omega))
    have reverse (a b : Fin 4) (g : Nat)
        (test : C22Q7BlockTable.Forbidden mirror a b g) :
        C22Q7BlockTable.Forbidden mirror b a g := by
      have arm : ∀ x y, C22Q7BlockTable.arm x y → C22Q7BlockTable.arm y x := by unfold C22Q7BlockTable.arm; decide +kernel
      have two : ∀ m x y, C22Q7BlockTable.allowedTwo m x y → C22Q7BlockTable.allowedTwo m y x := by unfold C22Q7BlockTable.allowedTwo; decide +kernel
      rcases test with ⟨h,e|e⟩|⟨h,ne,blocked⟩|⟨h,hi,ne⟩
      · exact Or.inl ⟨h,Or.inl e.symm⟩
      · exact Or.inl ⟨h,Or.inr (arm _ _ e)⟩
      · exact Or.inr (Or.inl ⟨h,Ne.symm ne,fun t=>blocked (two _ _ _ t)⟩)
      · exact Or.inr (Or.inr ⟨h,hi,Ne.symm ne⟩)
    have pairs (a b : Fin 4×Fin 20) (ha : a∈inGroup g) (hb : b∈inGroup g) :
        C22Q7BlockTable.near mirror (place a) (place b)=true := by
      have ia := inside ha
      have ib := inside hb
      unfold C22Q7BlockTable.near
      apply decide_eq_true
      intro bad
      change C22Q7BlockTable.Forbidden mirror a.1 b.1
        ((a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)) at bad
      rcases lt_trichotomy a.2.val b.2.val with earlier|same|later
      · rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=b.2.val-a.2.val by omega] at bad
        exact restricted _ _ _ _ earlier bad ⟨hasEdge ha,hasEdge hb⟩
      · rw [same] at bad
        simp [C22Q7BlockTable.Forbidden] at bad
      rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=a.2.val-b.2.val by omega] at bad
      exact restricted _ _ _ _ later (reverse _ _ _ bad) ⟨hasEdge hb,hasEdge ha⟩
    have cap := C22Q7BlockTable.bound mirror ((inGroup g).image place) (fun x hx y hy _=>by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact pairs a b ha hb)
    rwa [Finset.card_image_of_injOn placeOnce] at cap
  have count : D.card≤4*buckets := by
    have partition : D.card=∑ g : Fin buckets,(inGroup g).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [partition]
    calc
      _≤∑ _ : Fin buckets,4 := Finset.sum_le_sum (fun g _=>fibre g)
      _=4*buckets := by simp [buckets]
  have countExact : D.card=familyContacts P W := (Fintype.card_subtype _).symm
  rw [countExact,(fanFact% Erdos556External.TwoPathExtension.familyContacts_eq)] at count
  have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  simpa [all,buckets,fourSum,Nat.add_assoc] using count

#print axioms bound
end Erdos556External.C22Q7Block
