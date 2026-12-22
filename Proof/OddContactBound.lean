module
import all OddContactGeneral

namespace Erdos556External.OddContactBound
open Erdos556 RamseyC9
open OddContactPath (Rim TriangleFree Fresh single pair rows weight Has)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}

theorem bound (cap : Nat→Nat) (once : L.Nodup) (minimum : ∀ x∈L,d≤G.degreeIn L x)
    (proper : ∀ U : List (Fin n), U.Nodup → U.length<L.length → G.edgeCountIn U≤cap U.length)
    (tri : TriangleFree G L) (R : Rim G L c) (lo : 5≤c) (odd : c%2=1)
    (stock : 2*(c/4)+7≤d) :
    G.edgeCountIn L≤cap (L.length-c)+(c*(c/2))/2+cost c d (L.length-c) := by
  classical
  let X:=(List.finRange c).map R.C
  let U:=L.filter (fun x=>decide (x∉X))
  have xnd : X.Nodup := (List.nodup_finRange _).map R.once
  have und : U.Nodup := once.filter _
  have ext (x : Fin n) : x∈U ↔ x∈L ∧ x∉X := by simp [U]
  have inX (i : Fin c) : R.C i∈X := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have fresh (x) (mem : x∈U.toFinset) : Fresh R x := by
    obtain ⟨old,off⟩:=(ext x).mp (List.mem_toFinset.mp mem)
    exact ⟨old,fun i h=>off (h.symm ▸ inX i)⟩
  have part : (U++X).Perm L := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨und,xnd,fun x hx _ hy eq=>(ext x |>.mp hx).2 (eq.symm ▸ hy)⟩) once).mpr
    intro x
    rw [List.mem_append,ext]
    constructor
    · rintro (h|h)
      · exact h.1
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp h
      exact R.inside _
    intro h
    by_cases here:x∈X
    · exact Or.inr here
    exact Or.inl ⟨h,here⟩
  have cyl : X.length=c := by simp [X]
  have order := part.length_eq
  rw [List.length_append,cyl] at order
  have card : U.toFinset.card=L.length-c := by
    rw [List.toFinset_card_of_nodup und];omega
  have rows (x : Fin n) : G.degreeIn X x=weight R x := by
    rw [Graph.degreeIn,List.countP_map]
    unfold weight OddContactPath.rows
    rw [←List.toFinset_finRange]
    exact (List.nodup_finRange _).card_eq_countP.symm
  have degrees (x) (mem : x∈U.toFinset) :
      d≤weight R x+(U.toFinset.filter (fun y=>G.Adj x y)).card := by
    have large:=minimum x (fresh x mem).1
    have full : G.degreeIn L x=G.degreeIn (U++X) x:=part.symm.countP_eq _
    have eq : (U.toFinset.filter (fun y=>G.Adj x y)).card=G.degreeIn U x:=und.card_eq_countP
    rw [full,Graph.degreeIn_append,rows] at large
    rw [eq,add_comm];exact large
  have charged:=budget R tri lo odd stock U.toFinset fresh degrees
  rw [card] at charged
  have inner : 2*G.edgeCountIn X≤c*(c/2) := by
    rw [←G.degree_sum]
    have eq : (X.map (G.degreeIn X)).sum=sum R X.toFinset := by
      rw [←List.sum_toFinset _ xnd]
      exact Finset.sum_congr rfl (fun x _=>rows x)
    rw [eq]
    have small := sum_cap R (A:=X.toFinset) (h:=c/2) (by
      intro x hx
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
      exact single R tri (R.inside _))
    rwa [List.toFinset_card_of_nodup xnd,cyl] at small
  have sumEq : (U.map (G.degreeIn X)).sum=sum R U.toFinset := by
    rw [←List.sum_toFinset _ und]
    exact Finset.sum_congr rfl (fun x _=>rows x)
  have total:=G.edgeCountIn_perm part
  rw [G.edgeCountIn_append,sumEq] at total
  have cycle:=R.good
  have outside:=proper U und (by omega)
  rw [show U.length=L.length-c by omega] at outside
  have final : sum R U.toFinset≤cost c d (L.length-c) := by
    unfold cost
    rw [Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
    exact charged
  omega

#print axioms bound
end Erdos556External.OddContactBound
