module
import all OddSmallFactor

namespace Erdos556External.OddSmallThree
open RamseyC9 OddSmallLedger
open OddContactPath (Fresh Rim single pair weight TriangleFree)
open OddContactBound (sum)
open OddContactTight (refund rebate sparse product)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L c)

theorem lower (tri : TriangleFree G L) (lo : 17≤c) (stock : 2*(c/4)+5≤d)
    (E : Finset (Fin n)) (nonempty : E.Nonempty) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    d-c/4-4≤rebate R E := by
  let A:=E.filter (fun x=>c/4≤weight R x)
  obtain ⟨x,hx,cap⟩ : ∃ x∈E,(A.filter (fun y=>G.Adj x y)).card≤3 := by
    by_cases active : A.Nonempty
    · obtain ⟨x,xa,limit⟩:=sparse R lo A active
        (fun x hx=>fresh x (Finset.mem_filter.mp hx).1) (fun _ h=>(Finset.mem_filter.mp h).2)
      exact ⟨x,(Finset.mem_filter.mp xa).1,limit⟩
    obtain ⟨x,xe⟩:=nonempty
    exact ⟨x,xe,by simp [Finset.not_nonempty_iff_eq_empty.mp active]⟩
  let N := E.filter (fun y=>G.Adj x y)
  have deg : d≤weight R x+N.card := degree x hx
  by_cases big : c/4+2≤weight R x
  · let g := weight R x-c/4-1
    have pay : N.card*g≤rebate R E := by
      apply refund R (Finset.filter_subset _ _)
      intro y hy
      obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
      have lim:=pair R tri (fresh x hx) (fresh y mem) link
      unfold g
      omega
    have limit:=single R tri (fresh x hx).1
    have tax:=product (by omega : 1≤N.card) (by unfold g;omega : 1≤g)
    unfold g at *
    omega
  have pay : (N\A).card*1≤rebate R E := by
    apply refund R (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    intro y hy
    obtain ⟨mem,out⟩:=Finset.mem_sdiff.mp hy
    have below : ¬c/4≤weight R y := fun ge=>out (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,ge⟩)
    omega
  have bound : (N∩A).card≤3 := by
    refine (Finset.card_le_card ?_).trans cap
    intro y hy
    obtain ⟨mem,inA⟩:=Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨inA,(Finset.mem_filter.mp mem).2⟩
  have := Finset.card_sdiff_add_card_inter N A
  omega



theorem outerCost (tri : TriangleFree G L) (lo : 19≤c) (form : c%4=3) (stock : 2*(c/4)+5≤d)
    (E : Finset (Fin n)) (nonempty : E.Nonempty) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    sum R E≤cost c d E.card := by
  have pay := budget R tri (by omega) (by omega) (payment lo form stock) E fresh degree
  unfold score at pay
  have gain := Nat.mul_le_mul_left (d-c/4) (lower R tri (by omega) stock E nonempty fresh degree)
  have enough : 0<factor c d := by unfold factor;split_ifs<;>omega
  unfold cost
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos enough (by omega))).mpr
  rw [Nat.mul_comm (sum R E)]
  omega

#print axioms outerCost
end Erdos556External.OddSmallThree

namespace Erdos556External.OddSmallThree
open OddContactBound (sum)
open OddContactStrong (inner)
open Erdos556 RamseyC9
open OddContactPath (Rim TriangleFree Fresh single pair rows weight Has)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}

theorem bound (cap : Nat→Nat) (once : L.Nodup) (minimum : ∀ x∈L,d≤G.degreeIn L x)
    (proper : ∀ U : List (Fin n), U.Nodup → U.length<L.length → G.edgeCountIn U≤cap U.length)
    (tri : TriangleFree G L) (R : Rim G L c) (lo : 19≤c) (form : c%4=3)
    (stock : 2*(c/4)+5≤d) (big : c<L.length) :
    G.edgeCountIn L≤cap (L.length-c)+((c-1)*(c-1)/4+1)+cost c d (L.length-c) := by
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
  have present : U.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  have charged:=outerCost R tri lo form stock U.toFinset present fresh degrees
  rw [card] at charged
  have innerBound : G.edgeCountIn X≤(c-1)*(c-1)/4+1 := inner tri R (by omega)
  have sumEq : (U.map (G.degreeIn X)).sum=sum R U.toFinset := by
    rw [←List.sum_toFinset _ und]
    exact Finset.sum_congr rfl (fun x _=>rows x)
  have total:=G.edgeCountIn_perm part
  rw [G.edgeCountIn_append,sumEq] at total
  have cycle:=R.good
  have outside:=proper U und (by omega)
  rw [show U.length=L.length-c by omega] at outside
  omega

#print axioms bound
end Erdos556External.OddSmallThree
