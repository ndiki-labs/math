module
import all C37BridgeNumbers

/-! Consume the reflected paid cut on the actual minimum-separator
partition of the ambient colour graph. -/
namespace Erdos556External.C37BridgeDispatch

open Erdos556 SimpleGraph RamseyC9 Even47Numerics

universe u
set_option autoImplicit false

private theorem sideActual {V : Type u} [Fintype V] {n s d : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed,d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (raw : ambient.edgeCountIn (R.map embed)≤f R.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 37)
    (witness : C37BridgeNumbers.Side f s d S.length (A.length+S.length) (S.length+R.length)) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  obtain ⟨h,cost,test⟩ := witness
  have rLength : S.length+R.length-S.length=R.length := by omega
  rcases test with route | localCheck | crossCheck
  · rw [Nat.add_sub_cancel,rLength] at route
    rcases route with ⟨lower,k,ready⟩ | ⟨lower,k,ready⟩ | ⟨j,c,contacts,ready⟩ | ⟨tracks,ready⟩
    · exact C37AdaptiveCut.bound G ambient embed relation D minimal A S R once cover removed
        someA someR split minCore minRows right avoid cost ready
    · exact C37FarCut.bound G ambient embed relation D minimal A S R once cover removed
        someA someR split minCore minRows right avoid cost ready
    · exact C37NearCut.bound G ambient embed relation D minimal A S R once cover removed
        someA someR split minCore minRows right avoid cost ready
    exact C37PackedPaid.bound G ambient embed relation D minimal A S R once cover removed
      someA someR split minCore minRows right avoid cost ready
  all_goals
    have unique : (A.map embed++S.map embed++R.map embed).Nodup := by
      simpa only [List.map_append] using once.map embed.injective
    have noCross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) : ¬ambient.Adj x y := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact fun e=>split u hu v hv ((relation u v).2 e)
    have price : f (S.length+R.length)+pairs (A.map embed++S.map embed).length-
        pairs (S.map embed).length-(h+1)≤f s := by
      simpa only [List.length_append,List.length_map] using cost
  · unfold C37BridgeNumbers.Local at localCheck
    rw [Nat.add_sub_cancel] at localCheck
    have result := C37LocalPaid.bound ambient (A.map embed) (S.map embed) (R.map embed)
      unique noCross minRows (by simpa only [List.length_map] using localCheck) right avoid
    exact result.trans price
  unfold C37BridgeNumbers.Crossing at crossCheck
  rw [Nat.add_sub_cancel,rLength] at crossCheck
  exact C37CrossingPaid.bound ambient (A.map embed) (S.map embed) (R.map embed) unique noCross minRows
    (by simpa only [List.length_map] using crossCheck.1) right raw price
    (by simpa only [List.length_map,List.length_append] using crossCheck.2) avoid

theorem actual {V : Type u} [Fintype V] {n s d : Nat} {f : Nat → Nat}
    (G : SimpleGraph V) (ambient : Graph n) (embed : V ↪ Fin n)
    (relation : ∀ x y,G.Adj x y ↔ ambient.Adj (embed x) (embed y))
    (D : Set V) (minimal : ∀ U : Set V,U.ncard<D.ncard → (G.induce Uᶜ).Connected)
    (A S R : List V) (once : (A++S++R).Nodup) (cover : ∀ x : V,x∈A++S++R)
    (removed : ∀ x : V,x∈S ↔ x∈D) (someA : A≠[]) (someR : R≠[])
    (split : ∀ x∈A,∀ y∈R,¬G.Adj x y)
    (minCore : ∀ x,d≤TwoPathExtension.degree G.Adj x)
    (minRows : ∀ x∈A.map embed++S.map embed++R.map embed,
      d≤ambient.degreeIn ((A.map embed)++(S.map embed)++(R.map embed)) x)
    (left : ambient.edgeCountIn ((A.map embed)++(S.map embed))≤f (A.length+S.length))
    (right : ambient.edgeCountIn ((S.map embed)++(R.map embed))≤f (S.length+R.length))
    (rawA : ambient.edgeCountIn (A.map embed)≤f A.length)
    (rawR : ambient.edgeCountIn (R.map embed)≤f R.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact ambient 37)
    (cert : C37BridgeNumbers.Paid f s d S.length (A.length+S.length) (S.length+R.length)) :
    ambient.edgeCountIn ((A.map embed)++(S.map embed)++(R.map embed))≤f s := by
  rcases cert with old | newer | other
  · have onceMapped : (A.map embed++S.map embed++R.map embed).Nodup := by
      simpa only [List.map_append] using once.map embed.injective
    have cross (x : Fin n) (hx : x∈A.map embed) (y : Fin n) (hy : y∈R.map embed) :
        ¬ambient.Adj x y := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact fun e => split a ha b hb ((relation a b).2 e)
    exact C51HamiltonPaidDispatch.actual ambient _ _ _ onceMapped cross minRows
      (by simpa only [List.length_append,List.length_map] using left)
      (by simpa only [List.length_append,List.length_map] using right) avoid
      (by simpa only [List.length_append,List.length_map] using old)
  · exact sideActual G ambient embed relation D minimal A S R once cover removed someA someR split minCore
      (fun x hx => minRows x (List.mem_append_left _ (List.mem_append_left _ hx))) right rawR avoid newer
  have move1 : (R++S++A).Perm (A++(R++S)) := List.perm_append_comm
  have move2 : (R++S).Perm (S++R) := List.perm_append_comm
  have swap : (R++S++A).Perm (A++S++R) := by
    simpa only [List.append_assoc] using move1.trans (move2.append_left A)
  have swapMapped : (R.map embed++S.map embed++A.map embed).Perm (A.map embed++S.map embed++R.map embed) := by
    simpa only [List.map_append] using swap.map embed
  have swappedDegree (x : Fin n) (hx : x∈R.map embed) :
      d≤ambient.degreeIn (R.map embed++S.map embed++A.map embed) x := by
    rw [show ambient.degreeIn (R.map embed++S.map embed++A.map embed) x=
      ambient.degreeIn (A.map embed++S.map embed++R.map embed) x from swapMapped.countP_eq _]
    exact minRows x (List.mem_append_right _ hx)
  have swappedRight : ambient.edgeCountIn (S.map embed++A.map embed)≤f (S.length+A.length) := by
    rw [ambient.edgeCountIn_perm List.perm_append_comm,Nat.add_comm]
    exact left
  have alternative : C37BridgeNumbers.Side f s d S.length (R.length+S.length) (S.length+A.length) := by
    rwa [Nat.add_comm R.length S.length,Nat.add_comm S.length A.length]
  have paid := sideActual G ambient embed relation D minimal R S A
    (swap.nodup_iff.mpr once) (fun x => swap.symm.subset (cover x)) removed someR someA
    (fun x hx y hy e=>split y hy x hx e.symm) minCore swappedDegree swappedRight rawA avoid alternative
  rwa [ambient.edgeCountIn_perm swapMapped] at paid

#print axioms actual
end Erdos556External.C37BridgeDispatch
