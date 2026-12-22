module
import all Erdos556External.FourRowFans
import all Erdos556External.FourBlockSelection
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.Ring.Int

/-! Private candidate, Christian Hissibini. Source134/odd137 first count:
recruit the window AND its six real common exterior neighbours. The two
successive full complements preserve every vertex outside P and Q.
This is a necessary producer, not yet the exterior-path extension. -/
namespace Erdos556External.ThreeSegmentFan
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside outsideContacts degree_split card_outside)
open scoped Classical
universe u
set_option autoImplicit false

abbrev Exterior {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j):=
  Outside (liftOutside P Q apart)

private theorem sum_four (f:Fin 4 → Nat):(∑i:Fin 4,f i)=f 0+f 1+f 2+f 3 := by
  have whole:(Finset.univ:Finset (Fin 4))={0,1,2,3}:=by decide
  simp [whole,Nat.add_assoc]

/-- A multiplication certificate replaces the concavity step in the source. -/
theorem contact_bound {p q A:Nat} (pLong:61 ≤ p) (qLong:7 ≤ q)
    (length:3*q+6 ≤ p) (budget:(q-2)*A ≤ 4*(p+q+1)):
    A+3*q ≤ p+15 := by
  have integerBudget:=Int.ofNat_le.mpr budget
  simp only [Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ q),Nat.cast_add,Nat.cast_ofNat] at integerBudget
  by_contra absent
  have bad:(p:Int)-3*(q:Int)+16 ≤ (A:Int):=by omega
  have product:=mul_nonneg (show (0:Int) ≤ (q:Int)-7 by omega)
    (show (0:Int) ≤ (p:Int)-3*(q:Int)-6 by omega)
  have comparison:=mul_le_mul_of_nonneg_right bad (show (0:Int) ≤ (q:Int)-2 by omega)
  ring_nf at product comparison integerBudget
  omega

theorem recruit {V:Type u} [Fintype V] {p q δ b:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1))
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P)
    (pLong:61 ≤ p) (qLong:7 ≤ q) (length:3*q+6 ≤ p):
    ∃k:Nat,∃room:k+3 ≤ q,∃B:Path G.Adj 4,
      (∀r:Fin 4,B.vertex r=Q.vertex ⟨k+r.val,by have h:=r.isLt;omega⟩) ∧
      Nonempty (FourRowFans.SixFan (fun r (z:Exterior P Q apart)=>G.Adj (B.vertex r) z.val.val)) := by
  classical
  obtain ⟨k,room,B,positions,budget⟩:=FourBlockSelection.select (fun _ _ h=>h.symm) P Q apart absent qLong
  let T:=liftOutside P Q apart
  let Z:=Exterior P Q apart
  let W:Fin 4 → Outside P:=fun r=>⟨B.vertex r,by intro i;rw [positions r];exact apart i _⟩
  let CP:Fin 4 → Nat:=fun r=>contacts P (B.vertex r)
  let CQ:Fin 4 → Nat:=fun r=>contacts Q (B.vertex r)
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts T (W r)
  have pBound:CP 0+CP 1+CP 2+CP 3+3*q ≤ p+15 := by
    have bound:=contact_bound pLong qLong length budget
    simpa only [sum_four,CP] using bound
  have qBound (r:Fin 4):CQ r ≤ q := by
    dsimp only [CQ]
    rw [positions r]
    exact TwoPathExtension.contacts_at_vertex_bound (fun _ h=>G.irrefl h) Q _
  have split (r:Fin 4):TwoPathExtension.degree G.Adj (B.vertex r)=CP r+CQ r+CZ r := by
    have first:=degree_split P (B.vertex r)
    have second:=degree_split T (W r)
    have physical:outsideContacts P (B.vertex r)=TwoPathExtension.degree (outsideEdge P) (W r):=
      Fintype.card_congr (Equiv.refl _)
    have toQ:contacts T (W r)=CQ r:=Fintype.card_congr (Equiv.refl _)
    rw [physical] at first
    rw [toQ] at second
    change TwoPathExtension.degree (outsideEdge P) (W r)=CQ r+CZ r at second
    change TwoPathExtension.degree G.Adj (B.vertex r)=CP r+CQ r+CZ r
    change TwoPathExtension.degree G.Adj (B.vertex r)=CP r+
      TwoPathExtension.degree (outsideEdge P) (W r) at first
    omega
  have physicalOrder:Fintype.card V=p+q+2+Fintype.card Z := by
    have first:=card_outside P
    have second:=card_outside T
    simp only [←Nat.card_eq_fintype_card] at first second ⊢
    change Nat.card (Outside P)=q+1+Nat.card Z at second
    omega
  have dense:Fintype.card Z+30 < CZ 0+CZ 1+CZ 2+CZ 3 := by
    have m0:=minimum (B.vertex 0)
    have m1:=minimum (B.vertex 1)
    have m2:=minimum (B.vertex 2)
    have m3:=minimum (B.vertex 3)
    have s0:=split 0
    have s1:=split 1
    have s2:=split 2
    have s3:=split 3
    have c0:=qBound 0
    have c1:=qBound 1
    have c2:=qBound 2
    have c3:=qBound 3
    omega
  have actualDense:Fintype.card Z+30 <
      Fintype.card {z:Z // G.Adj (B.vertex 0) z.val.val}+
      Fintype.card {z:Z // G.Adj (B.vertex 1) z.val.val}+
      Fintype.card {z:Z // G.Adj (B.vertex 2) z.val.val}+
      Fintype.card {z:Z // G.Adj (B.vertex 3) z.val.val} := by
    have transport (r:Fin 4):CZ r=Nat.card {z:Z // G.Adj (B.vertex r) z.val.val} := by
      dsimp only [CZ,outsideContacts,outsideEdge,W]
      exact @Fintype.card_eq_nat_card _ _
    have c0:CZ 0=Fintype.card {z:Z // G.Adj (B.vertex 0) z.val.val}:=
      (transport 0).trans Nat.card_eq_fintype_card
    have c1:CZ 1=Fintype.card {z:Z // G.Adj (B.vertex 1) z.val.val}:=
      (transport 1).trans Nat.card_eq_fintype_card
    have c2:CZ 2=Fintype.card {z:Z // G.Adj (B.vertex 2) z.val.val}:=
      (transport 2).trans Nat.card_eq_fintype_card
    have c3:CZ 3=Fintype.card {z:Z // G.Adj (B.vertex 3) z.val.val}:=
      (transport 3).trans Nat.card_eq_fintype_card
    rw [←c0,←c1,←c2,←c3]
    exact dense
  obtain ⟨fan⟩:=FourRowFans.recruit (V:=Z) (fun r z=>G.Adj (B.vertex r) z.val.val) actualDense
  exact ⟨k,room,B,positions,⟨fan⟩⟩

#check recruit
#print axioms recruit
end Erdos556External.ThreeSegmentFan
