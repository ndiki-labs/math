module
import all Odd29FiveFanCertificate
import all Odd29FanExecute45
import all Odd34FanWitness

namespace Erdos556External.Odd29FiveFan
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd29FanData
set_option autoImplicit false
universe u

theorem exclude {V : Type u} [Fintype V] {p δ h : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ) (stock : 45≤δ)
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
  have guard : Odd29FiveFanCertificate.localBound S := by
    change (h=0 ∨ h=1 ∨ h=2) ∧ 2*5+count a+count d > 9+M.card ∧
      noCollision (ends h pair).1 (ends h pair).2 a=true ∧
      noCollision (ends h pair).1 (ends h pair).2 d=true ∧ Odd29FiveFanCertificate.oddGuard S
    rw [first,last]
    refine ⟨by omega,?_,canA,canD,?_⟩
    · omega
    trivial
  have result := Odd29FiveFanCertificate.choose h M pair a d admissible few guard
  have bPhysical (k : Core 5) : back S.b S.i S.j k=true ↔ G.Adj (Q.vertex k) b.val.val := by
    change back a (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksA k
  have cPhysical (k : Core 5) : back S.c S.i S.j k=true ↔ G.Adj (Q.vertex k) c.val.val := by
    change back d (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksD k
  let L := labels b c
  let base := Bounds.fromShape S
  have lower : ∀ i j,base.known i j=true → G.Adj (L i) (L j) := known_real b c S rfl bPhysical cPhysical
  have upper : ∀ i j,G.Adj (L i) (L j) → base.upper i j=true := upper_real b c S rfl bPhysical cPhysical
  have execute (E : Bounds 5) (lo : ∀ i j,E.known i j=true → G.Adj (L i) (L j))
      (hi : ∀ i j,G.Adj (L i) (L j) → E.upper i j=true)
      (plan : Odd29FiveFanCertificate.Selected E) : False :=
    Odd29FanExecute45.exclude G minimum margin stock (by decide) P Q apart standard detour b c different E lo hi plan
  rcases result with done|⟨e,no,yes⟩
  · exact execute base lower upper done
  by_cases actual : G.Adj (L e.1) (L e.2)
  · apply execute (base.test e true) ?_ ?_ yes
    · intro i j hit
      change (base.known i j || (true && sameEdge i j e.1 e.2))=true at hit
      rcases Bool.or_eq_true_iff.mp hit with usual|extra
      · exact lower _ _ usual
      rcases of_decide_eq_true (Bool.and_eq_true_iff.mp extra).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact actual
      exact actual.symm
    intro i j hit
    change (base.upper i j && (true || !sameEdge i j e.1 e.2))=true
    simp [upper i j hit]
  apply execute (base.test e false) ?_ ?_ no
  · intro i j hit
    apply lower i j
    simpa only [Bounds.test,Bool.false_and,Bool.or_false] using hit
  intro i j hit
  change (base.upper i j && (false || !sameEdge i j e.1 e.2))=true
  simp only [Bool.false_or,Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨upper i j hit,Bool.eq_false_of_not_eq_true ?_⟩
  intro extra
  apply actual
  rcases of_decide_eq_true extra with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hit
  exact hit.symm

#print axioms exclude
end Erdos556External.Odd29FiveFan
