module
import all C34FiveHeavyCertificate
import all Odd34FanWitness

namespace Erdos556External.C34FiveHeavyExclusion
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p δ h surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 5≤surplus) (stock : 30≤δ+surplus) (long : 14≤p) (slack : 16≤p ∨ Fintype.card V+6≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (room : h+3≤5)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Core 5)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (bCap : contacts Q b.val.val≤3) (cCap : contacts Q c.val.val≤3)
    (heavy : 9<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) : False := by
  classical
  have ne : i≠j := fun eq=>by have near:=gap.2.1;rw [eq] at near;omega
  obtain ⟨a,canA,countA,linksA,_⟩ := Odd34FanWitness.weak G P Q apart detour b i j ne bi bj bCap
  obtain ⟨d,canD,countD,linksD,_⟩ := Odd34FanWitness.weak G P Q apart detour c i j ne ci cj cCap
  let M := missing G Q h
  have ceiling := coreBudget G Q h room
  change M.card+_+_≤2*5 at ceiling
  have admissible : ∀ e∈M,e∈available h := by
    intro e mem
    exact in_available h e ((Finset.mem_filter.mp mem).2.1)
  have few : M.card≤6 := by omega
  obtain ⟨pair,first,last⟩ := Odd35LowWitness.classify_ends room i j gap
  change (ends h pair).1=i at first
  change (ends h pair).2=j at last
  let S : Shape 5 := ⟨h,M,(ends h pair).1,(ends h pair).2,a,d⟩
  have guard : C34FiveHeavySearch.localBound S := by
    change h≤2 ∧ 9+M.card <10+count a+count d ∧
      noCollision (ends h pair).1 (ends h pair).2 a=true ∧
      noCollision (ends h pair).1 (ends h pair).2 d=true
    rw [first,last]
    exact ⟨by omega,by omega,canA,canD⟩
  obtain ⟨plan,checked⟩ := C34FiveHeavyCertificate.choose h M pair a d (by omega) admissible few guard
  have bPhysical (k : Core 5) : back S.b S.i S.j k=true ↔ G.Adj (Q.vertex k) b.val.val := by
    change back a (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksA k
  have cPhysical (k : Core 5) : back S.c S.i S.j k=true ↔ G.Adj (Q.vertex k) c.val.val := by
    change back d (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksD k
  exact C34StrongFanTree.exclude G minimum margin six stock long slack (by decide) P Q apart standard detour
    b c different (Odd29FanData.Bounds.fromShape S) (known_real b c S rfl bPhysical cPhysical)
      (upper_real b c S rfl bPhysical cPhysical) plan checked

#print axioms exclude
end Erdos556External.C34FiveHeavyExclusion
