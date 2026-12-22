module
import all OddSmallLedger

namespace Erdos556External.OddSmallOne

open RamseyC9 OddSmallLedger
open OddContactPath (Fresh Rim single pair weight TriangleFree)
open OddContactBound (sum sum_floor sum_cap sum_mono cutoff)
open OddContactTight (rebate refund sparse product oriented)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3600000

def multiplier (c d : Nat) := d-2*(c/4)-1
def gain (c d : Nat) := d-c/4-1-2*(d-c/4-1)/multiplier c d

private theorem cover {g m y : Nat} (lo : 3≤g) (wide : 3≤m) (close : m≤y+1) :
    m*(1+g)≤2*y*g := by
  have prod : m+2*g≤m*g := by
    obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le wide
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le lo
    rw [show (3+x)*(3+z)=9+3*z+3*x+x*z by ring]
    omega
  have h:=Nat.mul_le_mul_right g close
  rw [Nat.add_mul,Nat.one_mul] at h
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

theorem payment {c d : Nat} (lo : 17≤c) (form : c%4=1) (stock : 2*(c/4)+4≤d) :
    Applies c d (multiplier c d) (multiplier c d-2) (multiplier c d*(c/4)) := by
  refine ⟨by omega,Nat.le_refl _,?_⟩
  intro t w y a s positive minimum mass cap ordered volume pair low path
  have short : t≤3 := by
    apply OddContactBound.three (c:=c)
    calc
      _ = (t-1)*cutoff c+cutoff c := by rw [←Nat.succ_mul,show (t-1).succ=t by omega]
      _ ≤ _ := by omega
  unfold cutoff at minimum low mass
  let k:=c/4
  let g:=k-a
  let m:=multiplier c d
  have msize : 3≤m := by unfold m multiplier;omega
  have mk : m+2*k+1=d := by unfold m multiplier k;omega
  have top : c=4*k+1 := by unfold k;omega
  have high : w≤2*k := by omega
  have subtotal : a+g=k := by unfold g k;omega
  have active : 1≤g := by omega
  have paid : m*s≤m*(k*t)+2*y*g := by
    by_cases enough : m≤y
    · have small : s≤k*t+2*g := by
        rcases (by omega : t=1 ∨ t=2 ∨ t=3) with rfl|rfl|rfl
        · norm_num at cap ⊢;omega
        · have := ordered rfl;omega
        omega
      calc
        _ ≤ m*(k*t+2*g) := Nat.mul_le_mul_left _ small
        _ = m*(k*t)+2*m*g := by ring
        _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ enough))
    have last : t=3 := by omega
    have full : 3≤g := by omega
    have tax := cover full msize (by omega : m≤y+1)
    calc
      _ ≤ m*(k*t+(1+g)) := Nat.mul_le_mul_left _ (by rw [last];omega)
      _ = m*(k*t)+m*(1+g) := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add le_rfl tax
  have cost : m*a+(m-2)*g+2*g=m*k := by
    rw [add_assoc,←Nat.add_mul,show m-2+2=m by omega,←Nat.mul_add,subtotal]
  change m*s+y*(m*a+(m-2)*g)≤m*k*(t+y)
  calc
    _ ≤ m*(k*t)+2*y*g+y*(m*a+(m-2)*g) := Nat.add_le_add paid le_rfl
    _ = m*k*t+y*(m*a+(m-2)*g+2*g) := by ring
    _ = _ := by rw [cost];ring

variable {n c d : Nat} {G : Graph n} {L : List (Fin n)}
  (R : Rim G L c) (tri : TriangleFree G L)

include tri

theorem outerCost (lo : 17≤c) (form : c%4=1) (stock : 2*(c/4)+4≤d)
    (E : Finset (Fin n)) (nonempty : E.Nonempty) (fresh : ∀ x∈E, Fresh R x)
    (degree : ∀ x∈E,d≤weight R x+(E.filter (fun y=>G.Adj x y)).card) :
    sum R E+gain c d≤(c/4)*E.card := by
  let k:=c/4
  let m:=multiplier c d
  have msize : 3≤m := by unfold m multiplier;omega
  have mk : m+2*k+1=d := by unfold m multiplier k;omega
  by_cases active : ∃ x∈E,c/4+1≤weight R x
  · obtain ⟨x,hx,tall⟩:=active
    let N := E.filter (fun y=>G.Adj x y)
    have deg : d≤weight R x+N.card := degree x hx
    let g:=weight R x-k
    have pay : N.card*g≤rebate R E := by
      apply refund R (Finset.filter_subset _ _)
      intro y hy
      obtain ⟨mem,link⟩:=Finset.mem_filter.mp hy
      have lim:=pair R tri (fresh x hx) (fresh y mem) link
      unfold g k;omega
    have top := single R tri (fresh x hx).1
    have prod:=product (by omega : 1≤N.card) (by unfold g k;omega : 1≤g)
    have base : d-k-1≤rebate R E := by unfold g at pay prod;unfold k at *;omega
    have total := budget R tri (by omega) (by omega) (payment lo form stock) E fresh degree
    change m*sum R E+(m-2)*rebate R E≤m*k*E.card at total
    have charge := Nat.mul_le_mul_left (m-2) base
    have paid : m*(sum R E+(d-k-1))≤m*(k*E.card)+2*(d-k-1) := by
      have eq : (m-2)*(d-k-1)+2*(d-k-1)=m*(d-k-1) := by
        rw [←Nat.add_mul,show m-2+2=m by omega]
      rw [Nat.mul_add,←Nat.mul_assoc]
      omega
    have excess : sum R E+(d-k-1)-k*E.card≤2*(d-k-1)/m := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<m)).mpr
      rw [Nat.mul_comm _ m,Nat.mul_sub]
      omega
    have enough : sum R E≤k*E.card := by
      rw [Nat.mul_assoc] at total
      exact Nat.le_of_mul_le_mul_left (by omega : m*sum R E≤m*(k*E.card)) (by omega)
    unfold gain
    change sum R E+(d-k-1-2*(d-k-1)/m)≤k*E.card
    omega
  push Not at active
  let A:=E.filter (fun x=>k≤weight R x)
  obtain ⟨x,hx,cap⟩ : ∃ x∈E,(A.filter (fun y=>G.Adj x y)).card≤3 := by
    by_cases existsTall : A.Nonempty
    · obtain ⟨x,xa,limit⟩:=sparse R lo A existsTall
        (fun x hx=>fresh x (Finset.mem_filter.mp hx).1) (fun _ h=>(Finset.mem_filter.mp h).2)
      exact ⟨x,(Finset.mem_filter.mp xa).1,limit⟩
    obtain ⟨x,xe⟩:=nonempty
    exact ⟨x,xe,by simp [Finset.not_nonempty_iff_eq_empty.mp existsTall]⟩
  let N := E.filter (fun y=>G.Adj x y)
  have deg : d≤weight R x+N.card := degree x hx
  have pay : (N\A).card*1≤rebate R E := by
    apply refund R (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    intro y hy
    obtain ⟨mem,out⟩:=Finset.mem_sdiff.mp hy
    have below : ¬k≤weight R y := fun ge=>out (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,ge⟩)
    unfold k at below;omega
  have bound : (N∩A).card≤3 := by
    refine (Finset.card_le_card ?_).trans cap
    intro y hy
    obtain ⟨mem,inA⟩:=Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨inA,(Finset.mem_filter.mp mem).2⟩
  have eq : sum R E+rebate R E=k*E.card := by
    unfold sum rebate
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _∈E,k := Finset.sum_congr rfl (fun y hy=>by have := active y hy;unfold k;omega)
      _ = _ := by simp [smul_eq_mul,Nat.mul_comm]
  have := Finset.card_sdiff_add_card_inter N A
  have xSmall := active x hx
  have floor : 2≤2*(d-k-1)/m :=
    (Nat.le_div_iff_mul_le (by omega : 0<m)).mpr (by omega)
  unfold gain
  change sum R E+(d-k-1-2*(d-k-1)/m)≤k*E.card
  have touch : weight R x≤k := by unfold k;omega
  omega

#print axioms outerCost
end Erdos556External.OddSmallOne

namespace Erdos556External.OddSmallOne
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
    (tri : TriangleFree G L) (R : Rim G L c) (lo : 17≤c) (form : c%4=1)
    (stock : 2*(c/4)+4≤d) (big : c<L.length) :
    G.edgeCountIn L+gain c d≤cap (L.length-c)+((c-1)*(c-1)/4+1)+(c/4)*(L.length-c) := by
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
end Erdos556External.OddSmallOne
