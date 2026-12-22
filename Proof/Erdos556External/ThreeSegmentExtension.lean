module
import all Erdos556External.ShortWindowDetours
import all Erdos556External.BicycleLengthBound

/-! Private candidate, Christian Hissibini. The three-segment extension
needed by the variable ramps. Witnesses and the window are recruited in
the real graph. The resulting Q-extension has the same ends and avoids
ALL of P. The small branch q=3..6 reuses the accepted constructor. -/
namespace Erdos556External.ThreeSegmentExtension
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension (Outside outsideEdge liftOutside OutsideExtension outsideContacts)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

private theorem sum_six (f:Fin 6 → Nat):
    (∑r:Fin 6,f r)=f 0+f 1+f 2+f 3+f 4+f 5 := by
  have whole:(Finset.univ:Finset (Fin 6))={0,1,2,3,4,5}:=by decide
  simp [whole,Nat.add_assoc]

theorem extend_large {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (pLong:61 ≤ p) (qLong:7 ≤ q) (length:3*q+6 ≤ p):
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases extended:Extends P
  · exact Or.inl extended
  right
  by_contra absent
  obtain ⟨k,room,B,positions,⟨fan⟩⟩:=ThreeSegmentFan.recruit G minimum margin bLong
    P Q apart extended pLong qLong length
  let T:=liftOutside P Q apart
  let Z:=Exterior P Q apart
  let v:Fin 6 → V:=fun r=>(fan.witness r).val.val
  let CP:Fin 6 → Nat:=fun r=>contacts P (v r)
  let CQ:Fin 6 → Nat:=fun r=>contacts Q (v r)
  let CZ:Fin 6 → Nat:=fun r=>outsideContacts T (fan.witness r).val
  have noLift:¬Extends T:=ShortWindowDetours.no_lifted_extension P Q apart absent
  have different:Function.Injective v := by
    intro a b same
    exact fan.injective (Subtype.ext (Subtype.ext same))
  have anchorFresh:∀i,P.vertex i≠B.vertex fan.first := by
    intro i
    rw [positions fan.first]
    exact apart i _
  have pPair (a b:Fin 6) (ab:a≠b):2*(CP a+CP b) < p+6 := by
    by_contra tooMany
    exact extended (CommonNeighborExtension.extend_through_common (fun _ _ h=>h.symm)
      (fun _ h=>G.irrefl h) P (v a) (v b) (B.vertex fan.first)
      (fun same=>ab (different same)) (fan.witness a).val.property (fan.witness b).val.property
      anchorFresh (fan.firstEdges a).symm (fan.firstEdges b)
      (by change p+6 ≤ 2*(CP a+CP b);omega))
  have pBound:2*(∑r:Fin 6,CP r) ≤ 3*p+15 := by
    have h01:=pPair 0 1 (by decide)
    have h23:=pPair 2 3 (by decide)
    have h45:=pPair 4 5 (by decide)
    rw [sum_six]
    omega
  have qEach (r:Fin 6):2*CQ r ≤ q+2 := by
    have sparse:=BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift (fan.witness r).val (fan.witness r).property
    have physical:contacts (edge:=(GraphPathComponents.outsideGraph G P).Adj)
        T (fan.witness r).val=CQ r:=Fintype.card_congr (Equiv.refl _)
    rw [physical] at sparse
    exact sparse
  have qBound:(∑r:Fin 6,CQ r) ≤ 3*q+6 := by
    have h0:=qEach 0
    have h1:=qEach 1
    have h2:=qEach 2
    have h3:=qEach 3
    have h4:=qEach 4
    have h5:=qEach 5
    rw [sum_six]
    omega
  have zBound:(∑r:Fin 6,CZ r) ≤ Fintype.card Z := by
    have bound:=ShortWindowDetours.neighbourhoods_card_bound G P Q apart k room B positions fan absent
    have transport (r:Fin 6):CZ r=Fintype.card {z:Z // G.Adj (v r) z.val.val}:=
      (ShortWindowDetours.exterior_contacts G P Q apart (fan.witness r).val).trans Nat.card_eq_fintype_card
    rw [sum_six]
    rw [transport 0,transport 1,transport 2,transport 3,transport 4,transport 5]
    simpa only [sum_six,Fintype.card_eq_nat_card,Z,v] using bound
  have lower:6*δ ≤ (∑r:Fin 6,CP r)+(∑r:Fin 6,CQ r)+(∑r:Fin 6,CZ r) := by
    have each (r:Fin 6):δ ≤ CP r+CQ r+CZ r := by
      have minimum':=minimum (v r)
      have split:=ShortWindowDetours.two_path_degree_split G P Q apart (fan.witness r).val
      change TwoPathExtension.degree G.Adj (v r)=CP r+CQ r+CZ r at split
      omega
    have h0:=each 0
    have h1:=each 1
    have h2:=each 2
    have h3:=each 3
    have h4:=each 4
    have h5:=each 5
    simp only [sum_six]
    omega
  have physicalOrder:Fintype.card V=p+q+2+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside T
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=q+1+Nat.card Z at second
    omega
  omega

/-- Both branches, preserving the actual full exterior of P. -/
theorem extend {V:Type u} [Fintype V] {p q δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:20 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (pLong:61 ≤ p) (qLong:3 ≤ q) (length:3*q+6 ≤ p):
    Extends P ∨ OutsideExtension P Q := by
  by_cases small:q ≤ 6
  · exact TwoPathExtension.small_outside_extension (fun _ _ h=>h.symm) (fun _ h=>G.irrefl h)
      minimum (by omega) P Q apart qLong small
  · exact extend_large G minimum margin bLong order pCap mCap P Q apart pLong (by omega) length

#check extend
#print axioms extend
end Erdos556External.ThreeSegmentExtension
