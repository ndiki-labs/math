module
import all Odd35LowData

namespace Erdos556External.Odd35LowWitness
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowData
open scoped Classical
set_option autoImplicit false
universe u

theorem exact_contacts {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart) (i j : Core q) (ne : i≠j)
    (first : G.Adj (Q.vertex i) w.val.val) (last : G.Adj (Q.vertex j) w.val.val)
    (cap : contacts Q w.val.val≤3) :
    ∃ a : Option (Core q), noCollision i j a=true ∧ contacts Q w.val.val=count a ∧
      ∀ k,back a i j k=true ↔ G.Adj (Q.vertex k) w.val.val := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have noNear (x y : Core q) (hitX : G.Adj (Q.vertex x) w.val.val) (hitY : G.Adj (Q.vertex y) w.val.val) :
      x.val+1≠y.val := by
    intro adjacent
    exact noLift (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) T w.val w.property
      x y adjacent hitX.symm hitY.symm)
  let N := (Finset.univ : Finset (Core q)).filter (fun k=>G.Adj w.val.val (Q.vertex k))
  have degree : N.card=contacts Q w.val.val := (Fintype.card_subtype _).symm
  by_cases extra : ∃ k : Core q,k≠i ∧ k≠j ∧ G.Adj (Q.vertex k) w.val.val
  · obtain ⟨k,ki,kj,hit⟩ := extra
    let A : Finset (Core q) := {i,j,k}
    have incl : A⊆N := by
      intro t present
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp [A] at present
      rcases present with rfl|rfl|rfl
      · exact first.symm
      · exact last.symm
      exact hit.symm
    have two : ({j,k} : Finset (Core q)).card=2 := by simp [kj.symm]
    have miss : i∉({j,k} : Finset (Core q)) := by simp [ne,ki.symm]
    have size : A.card=3 := by simpa [A,Finset.card_insert_of_notMem miss,two]
    have equal : A=N := Finset.eq_of_subset_of_card_le incl (by omega)
    refine ⟨some k,?_,?_,?_⟩
    · exact decide_eq_true ⟨ki,noNear k i hit first,noNear i k first hit,kj,noNear k j hit last,
        noNear j k last hit⟩
    · change contacts Q w.val.val=3
      rw [←equal,size] at degree
      exact degree.symm
    intro t
    have memN : t∈N ↔ G.Adj (Q.vertex t) w.val.val := by
      change t∈Finset.univ.filter _ ↔ _
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun edge=>edge.symm,fun edge=>edge.symm⟩
    rw [←memN,←equal]
    simp only [back,decide_eq_true_eq,Option.some.injEq,A,Finset.mem_insert,Finset.mem_singleton]
    rw [eq_comm (a:=k) (b:=t)]
  let A : Finset (Core q) := {i,j}
  have links (k : Core q) : k∈A ↔ G.Adj (Q.vertex k) w.val.val := by
    simp only [A,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact first
      exact last
    intro edge
    by_contra! apart
    exact extra ⟨k,apart.1,apart.2,edge⟩
  have equal : A=N := by
    ext k
    change k∈A ↔ k∈Finset.univ.filter _
    rw [links]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun edge=>edge.symm,fun edge=>edge.symm⟩
  have two : A.card=2 := by simp [A,ne]
  refine ⟨none,rfl,?_,?_⟩
  · change contacts Q w.val.val=2
    rw [←equal,two] at degree
    exact degree.symm
  intro k
  rw [←links]
  simp [back,A]

theorem classify_ends {q h : Nat} (room : h+3≤q) (i j : Core q)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3) :
    ∃ a : Fin 3,(ends (q:=q) h a).1=i ∧ (ends (q:=q) h a).2=j := by
  obtain ⟨left,middle,right⟩ := gap
  have kinds : (i.val=h ∧ j.val=h+2) ∨ (i.val=h ∧ j.val=h+3) ∨ (i.val=h+1 ∧ j.val=h+3) := by omega
  have under {d : Nat} (bound : d≤3) : h+d<q+1 := by omega
  rcases kinds with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩
  · refine ⟨0,Fin.ext ?_,Fin.ext ?_⟩
    · change h%(q+1)=i.val
      rw [Nat.mod_eq_of_lt (by omega),hi]
    change (h+2)%(q+1)=j.val
    rw [Nat.mod_eq_of_lt (by omega),hj]
  · refine ⟨1,Fin.ext ?_,Fin.ext ?_⟩
    · change h%(q+1)=i.val
      rw [Nat.mod_eq_of_lt (by omega),hi]
    change (h+3)%(q+1)=j.val
    rw [Nat.mod_eq_of_lt (by omega),hj]
  refine ⟨2,Fin.ext ?_,Fin.ext ?_⟩
  · change (h+1)%(q+1)=i.val
    rw [Nat.mod_eq_of_lt (by omega),hi]
  change (h+3)%(q+1)=j.val
  rw [Nat.mod_eq_of_lt (by omega),hj]

#print axioms exact_contacts
end Erdos556External.Odd35LowWitness
