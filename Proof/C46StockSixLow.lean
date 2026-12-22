module
import all Odd35SixLowCertificate
import all C46StockLowExecute
import all Odd35LowWitness

namespace Erdos556External.C46StockSixLow
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd35LowData Odd35LowWitness
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p δ h : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ) (stock : 38≤δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (room : h+3≤6)
    (whereAt : h=0 ∨ h=3)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Core 6)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (bCap : contacts Q b.val.val≤3) (cCap : contacts Q c.val.val≤3)
    (heavy : 14<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) : False := by
  classical
  have ne : i≠j := fun eq=>by have near:=gap.2.1;rw [eq] at near;omega
  obtain ⟨a,canA,countA,linksA⟩ := exact_contacts G P Q apart detour b i j ne bi bj bCap
  obtain ⟨d,canD,countD,linksD⟩ := exact_contacts G P Q apart detour c i j ne ci cj cCap
  let M := missing G Q h
  have ceiling := coreBudget G Q h room
  change M.card+_+_≤2*6 at ceiling
  have admissible : ∀ e∈M,e∈available h := by
    intro e mem
    exact in_available h e ((Finset.mem_filter.mp mem).2.1)
  have few : M.card≤3 := by omega
  obtain ⟨pair,first,last⟩ := classify_ends room i j gap
  let S : Shape 6 := ⟨h,M,(ends h pair).1,(ends h pair).2,a,d⟩
  have guard : Odd35SixLowCertificate.localBound S := by
    change (h=0 ∨ h=3) ∧ 2*6+count a+count d > 14+M.card ∧
      noCollision (ends h pair).1 (ends h pair).2 a=true ∧
      noCollision (ends h pair).1 (ends h pair).2 d=true
    rw [first,last]
    refine ⟨whereAt,?_,canA,canD⟩
    omega
  have result := Odd35SixLowCertificate.choose h M pair a d admissible few guard
  have bPhysical (k : Core 6) : back S.b S.i S.j k=true ↔ G.Adj (Q.vertex k) b.val.val := by
    change back a (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksA k
  have cPhysical (k : Core 6) : back S.c S.i S.j k=true ↔ G.Adj (Q.vertex k) c.val.val := by
    change back d (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksD k
  exact C46StockLowExecute.exclude G minimum margin stock (by decide) P Q apart standard detour b c
    different S rfl bPhysical cPhysical result

#print axioms exclude
end Erdos556External.C46StockSixLow
