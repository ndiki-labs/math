module
import all C20PrefixBlockTable
import all Odd32FanCarriers

namespace Erdos556External.C20PrefixBlock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u

theorem bound {V : Type u} (G : SimpleGraph V)
    {p : Nat} (P : Path G.Adj (p+1)) (roof : p≤17) (W : Fin 5→V)
    (restricted : ∀ (a b : Fin 5) (i j : Fin (p+1)),i.val < j.val →
      C20PrefixBlockTable.Forbidden a b (j.val-i.val) →
      ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j))) :
    (∑ r : Fin 5,contacts P (W r))≤15 := by
  classical
  let D := (Finset.univ : Finset (Fin 5×Fin (p+1))).filter (fun u=>G.Adj (W u.1) (P.vertex u.2))
  let buckets := 3
  let group (u : Fin 5×Fin (p+1)) : Fin buckets := ⟨u.2.val/6,by
    dsimp only [buckets]
    have := u.2.isLt
    omega⟩
  let inGroup (g : Fin buckets) := D.filter (fun a=>group a=g)
  let place (a : Fin 5×Fin (p+1)) : C20PrefixBlockTable.Label :=
    ⟨a.1,⟨a.2.val%6,Nat.mod_lt _ (by decide)⟩⟩
  have fibre (g : Fin buckets) : (inGroup g).card≤5 := by
    have inside {a} (member : a∈inGroup g) : a.2.val/6=g.val :=
      congrArg Fin.val (Finset.mem_filter.mp member).2
    have hasEdge {a} (member : a∈inGroup g) : G.Adj (W a.1) (P.vertex a.2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp member).1).2
    have placeOnce : Set.InjOn place (↑(inGroup g) : Set (Fin 5×Fin (p+1))) := by
      intro a ha b hb eq
      have same : a.1=b.1 := congrArg (fun z : C20PrefixBlockTable.Label=>z.1) eq
      have index : a.2.val%6=b.2.val%6 := congrArg (fun x=>x.2.val) eq
      have ia := inside ha
      have ib := inside hb
      exact Prod.ext same (Fin.ext (by omega))
    have reverse (a b : Fin 5) (g : Nat)
        (test : C20PrefixBlockTable.Forbidden a b g) :
        C20PrefixBlockTable.Forbidden b a g := by
      rcases test with ⟨one,e⟩|⟨lo,hi,ne,ok⟩
      · exact Or.inl ⟨one,e.symm⟩
      refine Or.inr ⟨lo,hi,Ne.symm ne,?_⟩
      rwa [min_comm b a,max_comm b a]
    have pairs (a b : Fin 5×Fin (p+1)) (ha : a∈inGroup g) (hb : b∈inGroup g) :
        C20PrefixBlockTable.near (place a) (place b)=true := by
      have ia := inside ha
      have ib := inside hb
      unfold C20PrefixBlockTable.near
      apply decide_eq_true
      intro bad
      change C20PrefixBlockTable.Forbidden a.1 b.1
        ((a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)) at bad
      rcases lt_trichotomy a.2.val b.2.val with earlier|same|later
      · rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=b.2.val-a.2.val by omega] at bad
        exact restricted _ _ _ _ earlier bad ⟨hasEdge ha,hasEdge hb⟩
      · rw [same] at bad
        simp [C20PrefixBlockTable.Forbidden] at bad
      rw [show (a.2.val%6-b.2.val%6)+(b.2.val%6-a.2.val%6)=a.2.val-b.2.val by omega] at bad
      exact restricted _ _ _ _ later (reverse _ _ _ bad) ⟨hasEdge hb,hasEdge ha⟩
    have cap := C20PrefixBlockTable.bound ((inGroup g).image place) (fun x hx y hy _=>by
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
      _=5*buckets := by simp [buckets]
  let E := Σ r : Fin 5, {i : Fin (p+1) // G.Adj (W r) (P.vertex i)}
  let rearrange : E ≃ {x : Fin 5×Fin (p+1) // G.Adj (W x.1) (P.vertex x.2)} :=
    ⟨fun x=>⟨(x.1,x.2.val),x.2.property⟩,fun x=>⟨x.val.1,⟨x.val.2,x.property⟩⟩,
     fun _=>rfl,fun _=>rfl⟩
  have countExact : Fintype.card E=D.card :=
    (Fintype.card_congr rearrange).trans (Fintype.card_subtype _)
  rw [←countExact,Fintype.card_sigma] at count
  exact count

#print axioms bound
end Erdos556External.C20PrefixBlock
