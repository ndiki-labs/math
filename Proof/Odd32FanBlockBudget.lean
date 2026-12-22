module
import all Odd32FanBlockTable
import all Odd32FanCarriers

namespace Erdos556External.Odd32FanBlockBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
universe u

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 4→V)
    (outside : ∀ i j,P.vertex i≠W j) (noStandard : ¬Extends P)
    (cross : ∀ a b : Fin 4,a≠b → ∀ i j : Fin (p+1),i.val+2≤j.val → j.val≤ i.val+5 →
      ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j))) :
    (∑ r : Fin 4,contacts P (W r))≤5*((p+6)/6) := by
  classical
  let D := (Finset.univ : Finset (Fin 4×Fin (p+1))).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  let buckets := (p+6)/6
  let group (u : Fin 4×Fin (p+1)) : Fin buckets := ⟨u.2.val/6,by
    dsimp only [buckets]
    have := u.2.isLt
    omega⟩
  let inGroup (g : Fin buckets) := D.filter (fun a=>group a=g)
  let place (a : Fin 4×Fin (p+1)) : Odd32FanBlockTable.Label :=
    ⟨a.1,⟨a.2.val%6,Nat.mod_lt _ (by decide)⟩⟩
  have fibre (g : Fin buckets) : (inGroup g).card≤5 := by
    have inside {a} (member : a∈inGroup g) : a.2.val/6=g.val :=
      congrArg Fin.val (Finset.mem_filter.mp member).2
    have hasEdge {a} (member : a∈inGroup g) : G.Adj (W a.1) (P.vertex a.2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
    have placeOnce : Set.InjOn place (↑(inGroup g) : Set (Fin 4×Fin (p+1))) := by
      intro a ha b hb eq
      have same : a.1=b.1 := congrArg (fun z : Odd32FanBlockTable.Label=>z.1) eq
      have index : a.2.val%6=b.2.val%6 := congrArg (fun x=>x.2.val) eq
      have ia := inside ha
      have ib := inside hb
      exact Prod.ext same (Fin.ext (by omega))
    have allowed (a b : Fin 4×Fin (p+1)) (ea : G.Adj (W a.1) (P.vertex a.2))
        (eb : G.Adj (W b.1) (P.vertex b.2)) (order : a.2.val<b.2.val) :
        (a.1=b.1 → b.2.val-a.2.val≠1) ∧ (a.1≠b.1 → b.2.val-a.2.val≤1 ∨ 6≤b.2.val-a.2.val) := by
      constructor
      · intro same difference
        exact noStandard (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P (W a.1)
          (fun j=>outside j a.1) a.2 b.2 (by omega) ea (same.symm ▸ eb))
      intro ne
      by_contra! forbidden
      exact cross a.1 b.1 ne a.2 b.2 (by omega) (by omega) ⟨ea,eb⟩
    have pairs (a b : Fin 4×Fin (p+1)) (ha : a∈inGroup g) (hb : b∈inGroup g) :
        Odd32FanBlockTable.near (place a) (place b)=true := by
      have ia := inside ha
      have ib := inside hb
      unfold Odd32FanBlockTable.near
      apply decide_eq_true
      change (a.1=b.1 → (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)≠1) ∧
        (a.1≠b.1 → (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)≤1 ∨
          6≤(a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6))
      rcases lt_trichotomy a.2.val b.2.val with earlier|same|later
      · rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=b.2.val-a.2.val by omega]
        exact allowed a b (hasEdge ha) (hasEdge hb) earlier
      · rw [same]
        simp
      rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=a.2.val-b.2.val by omega]
      exact ⟨fun eq=>(allowed b a (hasEdge hb) (hasEdge ha) later).1 eq.symm,
        fun ne=>(allowed b a (hasEdge hb) (hasEdge ha) later).2 ne.symm⟩
    have cap := Odd32FanBlockTable.bound ((inGroup g).image place) (fun x hx y hy _=>by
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
end Erdos556External.Odd32FanBlockBudget
