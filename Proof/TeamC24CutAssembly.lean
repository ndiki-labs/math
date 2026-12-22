module
import all TeamC24CutCheck
import all TeamC24Core

namespace Erdos556External.TeamC24CutAssembly
open RamseyC9 Even47Numerics TeamC24CutCheck
open TeamC24Core
set_option autoImplicit false

private theorem side_actual {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {f : Nat → Nat} {s d : Nat}
    (degree : ∀ x∈A++S++B,d≤G.degreeIn (A++S++B) x)
    (right : G.edgeCountIn (S++B)≤f (S++B).length)
    (rawRight : G.edgeCountIn B≤f B.length)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 24)
    (cert : Side f s d S.length (A++S).length (S++B).length) :
    G.edgeCountIn (A++S++B)≤f s := by
  have minimum (x : Fin n) (hx : x∈A) : d≤G.degreeIn (A++S++B) x :=
    degree x (List.mem_append_left _ (List.mem_append_left _ hx))
  obtain ⟨form,witness⟩ := cert
  cases form with
  | «local» h =>
    obtain ⟨price,licensed⟩ := witness
    exact (TeamC24LocalPaid.engine G A S B once noCross minimum
      (by simpa only [List.length_append,Nat.add_sub_cancel] using licensed) right avoid).trans price
  | spliced r inserts h =>
    obtain ⟨price,rawPrice,licensed⟩ := witness
    exact TeamC24SplicedPaid.bound G A S B once noCross minimum
      (by simpa only [List.length_append,Nat.add_sub_cancel] using licensed)
      right rawRight price (by simpa only [List.length_append,Nat.add_sub_cancel_left] using rawPrice) avoid
theorem engine : CutEngine Paid := by
  intro n G A S B once noCross f s d degree left right rawA rawB avoid certificate
  classical
  rcases certificate with old|first|second
  · exact TeamC24OldCut.actual G A S B once noCross degree left right avoid old
  · exact side_actual G A S B once noCross degree right rawB avoid first
  have swap : (B++S++A).Perm (A++S++B) := by
    have p : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
    have q : (B++S).Perm (S++B) := List.perm_append_comm
    simpa only [List.append_assoc] using p.trans (q.append_left A)
  have otherRight : G.edgeCountIn (S++A)≤f (S++A).length := by
    rw [G.edgeCountIn_perm List.perm_append_comm,List.length_append,Nat.add_comm,←List.length_append]
    exact left
  have otherDegree (x : Fin n) (hx : x∈B++S++A) : d≤G.degreeIn (B++S++A) x := by
    have agree : G.degreeIn (B++S++A) x=G.degreeIn (A++S++B) x := swap.countP_eq _
    rw [agree]
    exact degree x (swap.subset hx)
  have otherNoCross : ∀ x∈B,∀ y∈A,¬G.Adj x y :=
    fun x hx y hy e=>noCross y hy x hx (G.symmetric e)
  have moved : Side f s d S.length (B++S).length (S++A).length :=
    by simpa only [List.length_append,Nat.add_comm] using second
  have result := side_actual G B S A
    (swap.nodup_iff.mpr once) otherNoCross otherDegree otherRight rawA avoid moved
  rwa [G.edgeCountIn_perm swap] at result

#print axioms engine
end Erdos556External.TeamC24CutAssembly
