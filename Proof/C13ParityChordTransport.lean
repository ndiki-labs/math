module
import all C13ParityChordCertificate
import Mathlib.Data.Fintype.Basic

/-! Christian Hissibini, private. Transport the certified chord
implications to either orientation of the actual 14-cycle. -/
namespace Erdos556External.C13ParityChordTransport

open Erdos556 C13ParityChordTrace C13ParityChordCertificate
open C13LongChordHole (isEdge)
open RamseyC9 (cycleStep)
set_option autoImplicit false

theorem edge_swap (u v : Fin 14) : edge u v=edge v u := by
  by_cases less : u≤v
  · by_cases same : v≤u
    · rw [le_antisymm less same]
    simp [edge,less,same]
  have greater : v≤u := le_of_not_ge less
  simp [edge,less,greater]

theorem edge_match (a b x y : Fin 14) : edge a b=edge x y ↔ isEdge a b x y := by
  unfold isEdge
  constructor
  · intro h
    by_cases ab : a≤b <;> by_cases xy : x≤y <;> simp [edge,ab,xy] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr ⟨h.2,h.1⟩
    exact Or.inl ⟨h.2,h.1⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · rfl
  exact edge_swap _ _

private def shift (a i : Fin 14) : Fin 14 := cycleStep a i.val

private theorem shift_first : ∀ a,shift a 0=a := by decide +kernel
private theorem shift_next : ∀ a i,shift a (Erdos556.next i)=Erdos556.next (shift a i) := by decide +kernel
private theorem shift_injective : ∀ a,Function.Injective (shift a) := by decide +kernel
private theorem shift_surjective : ∀ a,Function.Surjective (shift a) := by decide +kernel

private theorem positions : ∀ a b : Fin 14,a≠b→a.val%2=b.val%2→
    ∃ k : Fin 3,shift a (chord k)=b ∨ shift b (chord k)=a := by
  decide +kernel

theorem no_red_parity (paint : Paint) (symmetric : ∀ u v,paint u v=paint v u)
    (h₁ h₂ : Fin 14) (hole : eval paint (edge h₁ h₂)=none)
    (palette : ∀ e,edge e.1 e.2≠edge h₁ h₂→e.1≠e.2→∃ c,eval paint e=some c)
    (avoid : Avoid paint) (rim : ∀ i,paint i (Erdos556.next i)=some false)
    (a b : Fin 14) (ne : a≠b) (parity : a.val%2=b.val%2) :
    paint a b≠some false := by
  intro red
  have solve (x y : Fin 14) (k : Fin 3) (atY : shift x (chord k)=y)
      (assumed : paint x y=some false) : False := by
    let p (u v : Fin 14) := paint (shift x u) (shift x v)
    have pSymm (u v : Fin 14) : p u v=p v u := symmetric _ _
    obtain ⟨u,hu⟩ := shift_surjective x h₁
    obtain ⟨v,hv⟩ := shift_surjective x h₂
    let h := edge u v
    have pHole : eval p h=none := by
      rw [actual_edge p pSymm]
      change paint (shift x u) (shift x v)=none
      rw [hu,hv,←actual_edge paint symmetric]
      exact hole
    have pPalette (e : Edge) (notHole : edge e.1 e.2≠h) (different : e.1≠e.2) :
        ∃ c,eval p e=some c := by
      let U := shift x e.1
      let V := shift x e.2
      have uv : U≠V := fun eq=>different (shift_injective x eq)
      have neq : edge U V≠edge h₁ h₂ := by
        intro eq
        have mat := (edge_match U V h₁ h₂).mp eq
        have before (i j : Fin 14) (w : shift x i=shift x j) := shift_injective x w
        have input : isEdge e.1 e.2 u v := by
          rcases mat with ⟨l,r⟩|⟨l,r⟩
          · exact Or.inl ⟨before _ _ (l.trans hu.symm),before _ _ (r.trans hv.symm)⟩
          exact Or.inr ⟨before _ _ (l.trans hv.symm),before _ _ (r.trans hu.symm)⟩
        exact notHole ((edge_match e.1 e.2 u v).mpr input)
      obtain ⟨c,hc⟩ := palette (U,V) neq uv
      exact ⟨c,hc⟩
    have pAvoid : Avoid p := by
      intro w c injective painted
      exact avoid (shift x ∘ w) c ((shift_injective x).comp injective) painted
    have pRim (i : Fin 14) : p i (Erdos556.next i)=some false := by
      change paint (shift x i) (shift x (Erdos556.next i))=some false
      rw [shift_next]
      exact rim _
    have pChord : p 0 (chord k)=some false := by
      change paint (shift x 0) (shift x (chord k))=some false
      rwa [shift_first,atY]
    exact excludes p pSymm h pPalette pHole pAvoid k pRim pChord
  obtain ⟨k,forward|reverse⟩ := positions a b ne parity
  · exact solve a b k forward red
  exact solve b a k reverse ((symmetric b a).trans red)

#print axioms no_red_parity
end Erdos556External.C13ParityChordTransport
