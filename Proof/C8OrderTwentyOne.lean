module
import all C8RimCoverData
import all C8LongestAttachments

/-! Christian Hissibini, private. At order 21 the longest-cycle cover and
actual low-degree deletions give a strict 103-edge cap. -/
namespace Erdos556External.C8OrderTwentyOne
open Erdos556 RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def payment (m n : Nat) : Nat :=
  C8RimCover.cycleCap m + ((List.range (n-m)).map (fun i=>
    min ((m+i)/2) (C8LongestAttachments.contactCap m+i))).sum

private theorem payment_step {m n : Nat} (short : m<n) :
    payment m n=payment m (n-1)+
      min ((n-1)/2) (C8LongestAttachments.contactCap m+(n-m-1)) := by
  unfold payment
  have split : n-m=(n-1-m)+1 := by omega
  have rangeSplit : List.range (n-m)=List.range (n-1-m)++[n-1-m] :=
    split ▸ List.range_succ
  rw [rangeSplit,List.map_append,List.sum_append]
  have first : m+(n-1-m)=n-1 := by omega
  have second : n-1-m=n-m-1 := by omega
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [first,second]
  omega

private theorem needed {m : Nat} (lo : 9≤m) (hi : m≤21) :
    payment m 21≤103 := by
  have concrete : ∀ m : Fin 22,9≤m.val → payment m.val 21≤103 := by decide +kernel
  exact concrete ⟨m,by omega⟩ lo

private theorem exterior_degree {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (long : 9≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (absent : ¬ContainsExact G 8)
    {v : Fin n} (away : ∀ i,v≠f i) :
    G.degreeIn (List.finRange n) v≤C8LongestAttachments.contactCap m+(n-m-1) := by
  obtain ⟨out,_,_,all,perm,size⟩ := Graph.partition_around f once
  have hit : v∈out := all v away
  have outCap := G.degreeIn_le_pred_length hit
  have split : G.degreeIn (List.finRange n) v=G.degreeIn out v+G.neighbourCountOn f v := by
    rw [←G.cycle_degree_eq_contacts,←G.degreeIn_append]
    unfold Graph.degreeIn
    exact perm.countP_eq _
  have contacts := C8LongestAttachments.bound G f long once rim longest absent away
  omega

private theorem labelled_cap {n m : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 9≤m) (hi : m≤21) (once : Function.Injective f)
    (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (absent : ¬ContainsExact G 8) :
    (G.induced f).edgeCount≤C8RimCover.cycleCap m := by
  obtain ⟨rows,paid⟩ := C8RimCover.certified lo hi
  exact C8RimCover.edge_cap (G.induced f) (by omega) rim
    (fun h=>absent (exact_cycle_of_induced G f once h)) rows paid

private theorem spanning_count {n : Nat} (G : Graph n) (f : Fin n → Fin n)
    (once : Function.Injective f) : (G.induced f).edgeCount=G.edgeCount := by
  obtain ⟨out,_,_,_,perm,size⟩ := Graph.partition_around f once
  have none : out=[] := List.length_eq_zero_iff.mp (by omega)
  rw [none,List.nil_append] at perm
  rw [←(G.induced f).edgeCountIn_finRange,G.edgeCountIn_induced,G.edgeCountIn_perm perm.symm,
    G.edgeCountIn_finRange]

theorem cap : ∀ n, n≤21 → ∀ (G : Graph n) {m : Nat} (long : 9≤m) (f : Fin m → Fin n),
    Function.Injective f → (∀ i,G.Adj (f i) (f (cycleStep i 1))) →
    ¬G.HasCycleAtLeast (m+1) → ¬ContainsExact G 8 → G.edgeCount≤payment m n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    intro hi G m long f once rim longest absent
    have order : m≤n := VertexSubset.order_le ⟨m,f,once⟩
    by_cases spanning : m=n
    · subst m
      have own := labelled_cap G f long hi once rim absent
      rw [spanning_count G f once] at own
      simpa [payment] using own
    have proper : m<n := by omega
    obtain ⟨v,away,low⟩ := G.exists_low_degree_outside_longest_cycle f (by omega) once rim longest proper
    have sparse := exterior_degree G f long once rim longest absent away
    let rest := (List.finRange n).erase v
    let label (i : Fin rest.length) : Fin n := rest[i.val]
    let H := G.induced label
    have size : rest.length=n-1 := by simp [rest]
    have nd : rest.Nodup := (List.nodup_finRange n).erase _
    have labelInj : Function.Injective label :=
      fun i j e=>Fin.ext (nd.eq_of_getElem_eq i.isLt j.isLt e)
    have indexed : (List.finRange rest.length).map label=rest := by
      apply List.ext_getElem
      · simp
      intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
    have represented (i : Fin m) : ∃ j : Fin rest.length,label j=f i := by
      have keep : f i∈rest :=
        (List.mem_erase_of_ne (away i).symm).mpr (List.mem_finRange _)
      rw [← indexed] at keep
      obtain ⟨j,_,e⟩ := List.mem_map.mp keep
      exact ⟨j,e⟩
    classical
    let newF (i : Fin m) := Classical.choose (represented i)
    have link (i : Fin m) : label (newF i)=f i := Classical.choose_spec (represented i)
    have newOnce : Function.Injective newF := fun i j e=>
      once ((link i).symm.trans ((congrArg label e).trans (link j)))
    have newRim (i : Fin m) : H.Adj (newF i) (newF (cycleStep i 1)) := by
      change G.Adj (label (newF i)) (label (newF (cycleStep i 1)))
      simpa only [link] using rim i
    have newLongest : ¬H.HasCycleAtLeast (m+1) := by
      rintro ⟨k,lo,cycle,inj,adj⟩
      exact longest ⟨k,lo,label ∘ cycle,labelInj.comp inj,adj⟩
    have restCap := smaller rest.length (by omega) (by omega) H long newF newOnce newRim
      newLongest (fun h=>absent (exact_cycle_of_induced G label labelInj h))
    have count : H.edgeCount=G.edgeCountIn rest := by
      rw [←H.edgeCountIn_finRange,Graph.edgeCountIn_induced,indexed]
    rw [count,size] at restCap
    have delete := G.edgeCountIn_erase (List.mem_finRange v)
    change G.edgeCountIn (List.finRange n)=G.edgeCountIn rest+G.degreeIn (List.finRange n) v at delete
    rw [Graph.edgeCountIn_finRange] at delete
    rw [payment_step proper]
    exact delete.le.trans (Nat.add_le_add restCap (le_min low sparse))

theorem contains (G : Graph 21) (dense : 104≤G.edgeCount) : ContainsExact G 8 := by
  classical
  by_contra absent
  obtain ⟨k,lo,f,once,rim⟩ := C8StrictQuarterCore.long_of_dense G (by omega)
  have more : 9≤k := by
    by_cases equal : k=8
    · subst k
      exact False.elim (absent ⟨f,once,rim⟩)
    omega
  let eligible (m : Nat) := 9≤m ∧ ∃ f : Fin m → Fin 21, Function.Injective f ∧
    ∀ i,G.Adj (f i) (f (cycleStep i 1))
  obtain ⟨m,⟨long,labels,inj,edges⟩,maximal⟩ :=
    exists_maximal_nat_of_bound eligible 21 ⟨k,more,f,once,rim⟩ (by
      intro d witness
      obtain ⟨_,label,labInj,_⟩ := witness
      exact VertexSubset.order_le ⟨d,label,labInj⟩)
  have longest : ¬G.HasCycleAtLeast (m+1) := by
    rintro ⟨length,lower,cycle,cycleInj,cycleRim⟩
    have max := maximal length ⟨by omega,cycle,cycleInj,cycleRim⟩
    omega
  have edgesCap := cap 21 (by decide) G long labels inj edges longest absent
  have numeric := needed long (VertexSubset.order_le ⟨m,labels,inj⟩)
  omega

structure Remaining : Prop where
  triangle : ∀ n (G : Graph n),22≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8
  latePentagon : ∀ n (G : Graph n),24≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ¬ContainsExact G 3 → ContainsExact G 5 → ContainsExact G 8

theorem ramsey_from_late_triangle_and_late_pentagon (remaining : Remaining) : RamseyProperty 8 29 := by
  apply C8OddGirthBudget.ramsey_from_triangle_and_late_pentagon
  refine ⟨?_,remaining.latePentagon⟩
  intro n G low hi connected floor dense tri
  by_cases early : n=21
  · subst n
    exact contains G (by omega)
  exact remaining.triangle n G (by omega) hi connected floor dense tri

#print axioms contains
#print axioms ramsey_from_late_triangle_and_late_pentagon
end Erdos556External.C8OrderTwentyOne
