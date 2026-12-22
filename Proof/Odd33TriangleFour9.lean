module
import all Odd33TriangleFourProfiles9
import all Odd33TriangleOutside9
import all Odd34TriangleOrder10

namespace Erdos556External.Odd33TriangleFour9
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open Odd33TriangleFourProfiles9 (slot matrix targetFlag score)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

private theorem routes {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (b x : Exterior P Q apart) (distinct : b≠x)
    (b0 : G.Adj (Q.vertex 0) b.val.val) (bx : G.Adj b.val.val x.val.val)
    (cross : ∀ i j : Fin 5,i.val%2≠j.val%2→G.Adj (Q.vertex i) (Q.vertex j))
    (choice : (G.Adj b.val.val (Q.vertex 2) ∧ ∃ j : Fin 5,(j=1 ∨ j=3 ∨ j=4) ∧ G.Adj x.val.val (Q.vertex j)) ∨
      (G.Adj b.val.val (Q.vertex 4) ∧ ∃ j : Fin 5,(j=1 ∨ j=2 ∨ j=3) ∧ G.Adj x.val.val (Q.vertex j))) :
    OutsideExtension P Q := by
  let extra (i : Fin 2) : Exterior P Q apart := if i=0 then b else x
  have injective : Function.Injective extra := by
    intro i j eq
    have options (k : Fin 2) : k=0 ∨ k=1 := by omega
    rcases options i with rfl|rfl <;> rcases options j with rfl|rfl <;>
      simp_all [extra,distinct,Ne.symm distinct]
  rcases choice with ⟨bi,j,jCases,xj⟩|⟨bi,j,jCases,xj⟩ <;> rcases jCases with rfl|rfl|rfl
  · let order (i : Fin 7) : Fin 7 := [0,5,6,1,2,3,4][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra injective (d:=2) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact b0
    · exact bx
    · exact xj
    · exact cross 1 2 (by decide)
    · exact cross 2 3 (by decide)
    exact cross 3 4 (by decide)
  · let order (i : Fin 7) : Fin 7 := [0,5,6,3,2,1,4][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra injective (d:=2) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact b0
    · exact bx
    · exact xj
    · exact cross 3 2 (by decide)
    · exact cross 2 1 (by decide)
    exact cross 1 4 (by decide)
  · let order (i : Fin 6) : Fin 7 := [0,1,2,5,6,4][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra injective (d:=1) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact cross 0 1 (by decide)
    · exact cross 1 2 (by decide)
    · exact bi.symm
    · exact bx
    exact xj
  · let order (i : Fin 7) : Fin 7 := [0,5,6,1,2,3,4][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra injective (d:=2) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact b0
    · exact bx
    · exact xj
    · exact cross 1 2 (by decide)
    · exact cross 2 3 (by decide)
    exact cross 3 4 (by decide)
  · let order (i : Fin 6) : Fin 7 := [0,5,6,2,1,4][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra injective (d:=1) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact b0
    · exact bx
    · exact xj
    · exact cross 2 1 (by decide)
    exact cross 1 4 (by decide)
  · let order (i : Fin 7) : Fin 7 := [0,5,6,3,2,1,4][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra injective (d:=2) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact b0
    · exact bx
    · exact xj
    · exact cross 3 2 (by decide)
    · exact cross 2 1 (by decide)
    exact cross 1 4 (by decide)

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ) (stock : p+17≤2*δ)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases standard : Extends P
  · exact Or.inl standard
  right
  by_contra detour
  let Z := Exterior P Q apart
  have none h (fit : h+3≤4) :
      ¬Nonempty (FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : Z)=>
          G.Adj (firstRows (liftOutside P Q apart) h fit r).val z.val.val) 2) := by
    rintro ⟨fan⟩
    exact Odd33TriangleDouble9.reject_fan G P Q apart minimum margin stock free standard detour
      (by decide) ⟨h,by omega⟩ fan
  obtain ⟨mode,lo,actual,covered⟩ :=
    Odd33TriangleFourProfiles9.profile G P Q apart minimum margin free standard detour none
  have modeZero : mode=0 := by omega
  subst mode
  have cross (i j : Fin 5) (opposite : i.val%2≠j.val%2) : G.Adj (Q.vertex i) (Q.vertex j) := by
    have test : ∀ i j : Fin 5,i.val%2≠j.val%2→matrix (targetFlag 0) i j=true := by decide +kernel
    exact (actual _ _).mp (test i j opposite)
  have cover (h : Fin 2) (z : Z) : ∃ r : Fin 4,G.Adj (Q.vertex (slot h r)) z.val.val := by
    by_contra! missing
    have upper : score (targetFlag 0) h≤11 :=
      (show ∀ h : Fin 2,score (targetFlag 0) h≤11 by decide +kernel) h
    have budget := covered h {z} (by simpa using missing)
    rw [Finset.card_singleton] at budget
    omega
  have neighbor (s : Outside P) : ∃ z : Z,G.Adj s.val z.val.val := by
    let U : Finset Z := Finset.univ.filter (fun x=>G.Adj s.val x.val.val)
    have bound := Odd33TriangleOutside9.count G P Q apart minimum stock free standard s U (fun z=>by simp [U])
    change 8≤U.card+(4+2)/2 at bound
    obtain ⟨z,mem⟩ := Finset.card_pos.mp (by omega : 0<U.card)
    exact ⟨z,(Finset.mem_filter.mp mem).2⟩
  obtain ⟨b,b0⟩ := neighbor ⟨Q.vertex 0,fun i=>apart i 0⟩
  obtain ⟨x,bx⟩ := neighbor b.val
  have distinct : b≠x := fun eq=>G.irrefl (eq.symm ▸ bx)
  have b0' : G.Adj (Q.vertex 0) b.val.val := b0
  obtain ⟨r,br⟩ := cover 1 b
  have bChoice : G.Adj b.val.val (Q.vertex 2) ∨ G.Adj b.val.val (Q.vertex 4) := by
    have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact False.elim (free _ _ _ (Q.step 0) b0' br)
    · exact Or.inl br.symm
    · exact False.elim (free _ _ _ (cross 0 3 (by decide)) b0' br)
    exact Or.inr br.symm
  apply detour
  apply routes G P Q apart b x distinct b0' bx cross
  rcases bChoice with b2|b4
  · obtain ⟨r,hit⟩ := cover 1 x
    refine Or.inl ⟨b2,slot 1 r,?_,hit.symm⟩
    have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact False.elim (free _ _ _ b2 bx hit)
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr rfl)
  obtain ⟨r,hit⟩ := cover 0 x
  refine Or.inr ⟨b4,slot 0 r,?_,hit.symm⟩
  have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases options with rfl|rfl|rfl|rfl
  · exact False.elim (free _ _ _ b0'.symm bx hit)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr rfl)

#print axioms extend
end Erdos556External.Odd33TriangleFour9
