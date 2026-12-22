module
import all C14Pair
import all C14Inner
import all C14Whole
namespace Erdos556External.C14FanRecruit
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open C16Shift C14Center
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u

section
variable {V : Type u} {p q : Nat} {G : SimpleGraph V}

private def backward (Q : Path G.Adj (q+1)) : Path G.Adj (q+1) :=
  ⟨fun i=>Q.vertex i.rev, Q.injective.comp Fin.rev_injective,by
    intro k
    change G.Adj (Q.vertex (Fin.castSucc (n:=q) k).rev) (Q.vertex (Fin.succ (n:=q) k).rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (Q.step (Fin.rev (n:=q) k)).symm⟩

private theorem restore (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (extended : OutsideExtension P (backward Q)) : OutsideExtension P Q := by
  obtain ⟨d,positive,small,R,first,last,apart⟩ := extended
  change R.vertex 0 = Q.vertex (Fin.rev 0) at first
  change R.vertex (Fin.last (q+d)) = Q.vertex (Fin.last q).rev at last
  rw [Fin.rev_zero] at first
  rw [Fin.rev_last] at last
  refine ⟨d,positive,small,backward R,?_,?_,fun i j=>apart i j.rev⟩
  · change R.vertex (Fin.rev 0) = Q.vertex 0
    rwa [Fin.rev_zero]
  change R.vertex (Fin.last (q+d)).rev = Q.vertex (Fin.last q)
  rwa [Fin.rev_last]

end

private theorem directional {V : Type u} [Fintype V] {δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 12≤δ+surplus) (heavy : 23≤2*δ+surplus)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (missing : ¬Target (G:=G) P Q apart) (y : Exterior P Q apart) (single : Single y 2) :
    False := by
  classical
  by_cases some : ∃ z : Exterior P Q apart,Pure z
  · obtain ⟨z,clean⟩ := some
    exact C14Pair.eliminate G minimum margin credit P Q apart standard detour missing z y clean single
  by_cases chord : G.Adj (Q.vertex 1) (Q.vertex 3) ∨ G.Adj (Q.vertex 1) (Q.vertex 4)
  · exact C14Inner.eliminate G minimum margin heavy P Q apart standard detour missing y single some chord
  exact C14Whole.eliminate G minimum margin heavy P Q apart standard detour missing some
    (fun h=>chord (Or.inl h)) (fun h=>chord (Or.inr h))

theorem recruit {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 11≤δ) (credit : 12≤δ+surplus) (heavy : 23≤2*δ+surplus)
    (exactLength : p=11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ i j : Fin 6,i.val+1<j.val ∧ (0 < i.val ∨ j.val < 5) ∧
      ∃ b c : Exterior P Q apart,C32GlobalFanRecruit.Witnesses i j b c := by
  classical
  subst p
  change Target (G:=G) P Q apart
  by_contra missing
  obtain ⟨y,single|single⟩ := C14Center.find G minimum stock P Q apart standard detour missing
  · exact directional G minimum margin credit heavy P Q apart standard detour missing y single
  let R := backward Q
  have disjoint : ∀ i j,P.vertex i≠R.vertex j := fun i j=>apart i j.rev
  have absent : ¬OutsideExtension P R := fun h=>detour (restore P Q h)
  let flip (x : Exterior P R disjoint) : Exterior P Q apart :=
    ⟨x.val,by
      intro i eq
      apply x.property i.rev
      apply Subtype.ext
      change Q.vertex i.rev.rev=x.val.val
      rw [Fin.rev_rev]
      exact congrArg Subtype.val eq⟩
  have reverseMissing : ¬Target (G:=G) P R disjoint := by
    rintro ⟨i,j,lt,ok,b,c,ne,ib,jb,ic,jc⟩
    have index : ∀ i j : Fin 6,i.val+1<j.val→(0 < i.val ∨ j.val < 5)→
        j.rev.val+1 < i.rev.val ∧ (0 < j.rev.val ∨ i.rev.val < 5) := by decide
    obtain ⟨lt',ok'⟩ := index i j lt ok
    apply missing
    refine ⟨j.rev,i.rev,lt',ok',flip b,flip c,?_,jb,ib,jc,ic⟩
    exact fun eq=>ne (Subtype.ext (congrArg (fun x : Exterior P Q apart=>x.val) eq))
  let y' : Exterior P R disjoint := ⟨y.val,fun i=>y.property i.rev⟩
  have single' : Single y' 2 := by
    refine ⟨single.1,?_⟩
    intro i hit
    exact Fin.rev_injective (single.2 i.rev hit)
  exact directional G minimum margin credit heavy P R disjoint standard absent reverseMissing y' single'

#print axioms recruit
end Erdos556External.C14FanRecruit
