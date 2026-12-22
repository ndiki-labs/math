module
import all C7TriangleRows
namespace Erdos556External.C7TriangleDiamond
open C7ThetaTrace C7ThetaRules C7TriangleGap C7TriangleRows
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
open scoped Classical
variable {n δ : Nat} {G : Graph n} {T : Tri G} (bd : Floor G δ)
include bd

theorem representatives (T : Tri G) (w : Fin n) :
    ∃ f : Fin 3→Fin n,(∀ i,Touch T i (f i)) ∧ Function.Injective f ∧ ∀ i,f i≠w := by
  obtain ⟨x,hx,nx⟩ := pluck bd T 0 {w} (by simp)
  obtain ⟨y,hy,ny⟩ := pluck bd T 1 {w,x} (by
    have := Finset.card_insert_le w ({x} : Finset (Fin n)); simp only [Finset.card_singleton] at this; omega)
  obtain ⟨z,hz,nz⟩ := pluck bd T 2 {w,x,y} (by
    have := Finset.card_insert_le x ({y} : Finset (Fin n)); simp only [Finset.card_singleton] at this
    have := Finset.card_insert_le w ({x,y} : Finset (Fin n)); omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nx ny nz
  refine ⟨![x,y,z],?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ny.2 h.symm).elim
    · exact (nz.2.1 h.symm).elim
    · exact (ny.2 h).elim
    · rfl
    · exact (nz.2.2 h.symm).elim
    · exact (nz.2.1 h).elim
    · exact (nz.2.2 h).elim
    rfl
  intro i
  fin_cases i
  · exact nx
  · exact ny.1
  exact nz.1

theorem diamond {i j : Fin 3} {w : Fin n} (ij : i≠j) (hi : Touch T i w)
    (hj : Touch T j w) : False := by
  obtain ⟨f,tf,inj,other⟩ := representatives bd T w
  let r : Option (Fin 3)→Fin n := fun a=>a.elim w f
  have one (a : Option (Fin 3)) : ∃ i,Touch T i (r a) := by
    cases a with
    | none => exact ⟨i,hi⟩
    | some a => exact ⟨a,tf a⟩
  have avoid (a : Fin 3) : ∃ k,a≠k ∧ Touch T k w := by
    by_cases h : a=i
    · subst a;exact ⟨j,ij,hj⟩
    exact ⟨i,h,hi⟩
  have two (a b : Option (Fin 3)) (diff : a≠b) :
      ∃ l k,l≠k ∧ Touch T l (r a) ∧ Touch T k (r b) ∧ r a≠r b := by
    cases a with
    | none =>
      cases b with
      | none => exact (diff rfl).elim
      | some b =>
        obtain ⟨k,e,h⟩ := avoid b
        exact ⟨k,b,e.symm,h,tf b,(other b).symm⟩
    | some a =>
      cases b with
      | none =>
        obtain ⟨k,e,h⟩ := avoid a
        exact ⟨a,k,e,tf a,h,other a⟩
      | some b =>
        have ab : a≠b := fun h=>diff (congrArg Option.some h)
        exact ⟨a,b,ab,tf a,tf b,fun e=>ab (inj e)⟩
  choose g out link using fun a=>deeper bd T (r a)
  have bound : 3+Fintype.card (Option (Fin 3))*δ≤n := by
    apply pack T (fun a=>ring T (g a)) (fun a _ h=>ring_out (out a) h)
    · intro a b diff
      obtain ⟨_,_,d,l,s,e⟩ := two a b diff
      exact second_apart bd d l s e (out a) (out b) (link a) (link b)
    intro a
    obtain ⟨_,t⟩ := one a
    exact second_large bd t (out a) (link a)
  simp only [Fintype.card_option,Fintype.card_fin] at bound
  have := bd.stock
  have := bd.small
  omega

#print axioms diamond
end Erdos556External.C7TriangleDiamond
