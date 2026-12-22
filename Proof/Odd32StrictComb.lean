module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence

namespace Erdos556External.Odd32StrictComb
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd32Comb%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.CombSweep name.getId))

macro "unfoldOdd32Comb" name:ident : tactic => do
  let ident := Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.CombSweep name.getId)
  `(tactic| unfold $ident)

theorem contacts_total {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (missing : ∀ i,¬G.Adj (Q.vertex 0) (P.vertex i)) :
    (∑ j : Fin (q+1),contacts P (Q.vertex j))≤p+q := by
  classical
  let E := Σ j : Fin (q+1),{i : Fin (p+1) // G.Adj (Q.vertex j) (P.vertex i)}
  let F := {ij : Fin (p+1) × Fin (q+1) // G.Adj (P.vertex ij.1) (Q.vertex ij.2)}
  let switch : E ≃ F :=
    ⟨fun t=>⟨(t.2.val,t.1),t.2.property.symm⟩,fun t=>⟨t.val.2,⟨t.val.1,t.property.symm⟩⟩,
      by rintro ⟨j,i,h⟩;rfl,by rintro ⟨⟨i,j⟩,h⟩;rfl⟩
  have count := Fintype.card_congr switch
  dsimp only [E] at count
  rw [Fintype.card_sigma] at count
  change (∑ j : Fin (q+1),contacts P (Q.vertex j))=Fintype.card F at count
  have notFirst (f : F) : 0<f.val.2.val := by
    by_contra! h
    have atZero : f.val.2=0 := Fin.ext (by change f.val.2.val=0; omega)
    exact missing f.val.1 (atZero ▸ f.property.symm)
  let code (f : F) : Fin (p+q) :=
    ⟨f.val.1.val+q-f.val.2.val,by have := f.val.1.isLt; have := notFirst f; omega⟩
  have collide (i i' : Fin (p+1)) (j j' : Fin (q+1))
      (ordered : i.val< i'.val) (qOrdered : j.val< j'.val)
      (gap : i'.val-i.val=j'.val-j.val) (first : G.Adj (P.vertex i) (Q.vertex j))
      (last : G.Adj (P.vertex i') (Q.vertex j')) : False := by
    let R := (odd32Comb% Erdos556External.CombSweep.detour) (fun {_ _} e=>e.symm)
      P Q apart i i' j j' ordered qOrdered gap first last
    refine absent ⟨2,by decide,by decide,R,?_,?_⟩
    · dsimp only [R]
      unfoldOdd32Comb Erdos556External.CombSweep.detour
      unfoldOdd32Comb Erdos556External.CombSweep.detourVertex
      simp only [dite_eq_left (show 0≤ i.val by omega)]
    · dsimp only [R]
      unfoldOdd32Comb Erdos556External.CombSweep.detour
      unfoldOdd32Comb Erdos556External.CombSweep.detourVertex
      simp only [dite_eq_right (show ¬p+2≤ i.val by omega),
        dite_eq_right (show ¬p+2≤ i'.val+1 by omega),show p+2-2=p by omega]
  have inj : Function.Injective code := by
    intro a b eq
    have num := congrArg Fin.val eq
    change a.val.1.val+q-a.val.2.val=b.val.1.val+q-b.val.2.val at num
    have al := a.val.2.isLt
    have bl := b.val.2.isLt
    rcases lt_trichotomy a.val.2.val b.val.2.val with order | same | order
    · exact False.elim (collide a.val.1 b.val.1 a.val.2 b.val.2 (by omega) order
        (by omega) a.property b.property)
    · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext same))
    exact False.elim (collide b.val.1 a.val.1 b.val.2 a.val.2 (by omega) order
      (by omega) b.property a.property)
  rw [count]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective code inj

#print axioms contacts_total
end Erdos556External.Odd32StrictComb
