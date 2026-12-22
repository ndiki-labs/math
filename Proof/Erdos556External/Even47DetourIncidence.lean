module
import all Erdos556External.FourRowNonconsecutive
import all Erdos556External.ShortWindowDetours
import all Erdos556External.BicycleLengthBound

/-! Christian Hissibini, private. Exact incidence budgets in the full
exterior of the standard path and of the detour. Shared by the short
and long extensions of the finite even window. -/
namespace Erdos556External.Even47DetourIncidence

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem contacts_total {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (noStandard : ¬Extends P) :
    (∑ j : Fin (q+1),contacts P (Q.vertex j))≤p+q+1 := by
  classical
  let E := (Σ j : Fin (q+1),{i : Fin (p+1) // G.Adj (Q.vertex j) (P.vertex i)})
  let F := {ij : Fin (p+1)×Fin (q+1) // G.Adj (P.vertex ij.1) (Q.vertex ij.2)}
  let switch : E ≃ F :=
    ⟨fun t=>⟨(t.2.val,t.1),t.2.property.symm⟩,fun t=>⟨t.val.2,⟨t.val.1,t.property.symm⟩⟩,
      by rintro ⟨j,i,h⟩;rfl,by rintro ⟨⟨i,j⟩,h⟩;rfl⟩
  have count := Fintype.card_congr switch
  change Fintype.card E=CombSweep.contactCount P Q at count
  dsimp only [E] at count
  rw [Fintype.card_sigma] at count
  change (∑ j : Fin (q+1),contacts P (Q.vertex j))=CombSweep.contactCount P Q at count
  rw [count]
  by_contra exceeded
  obtain ⟨R,first,last,_⟩ := CombSweep.extend_two (fun {_ _} edge=>edge.symm) P Q apart (by omega)
  exact noStandard ⟨2,by decide,by decide,R,first,last⟩

theorem four_split {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (W : Fin 4 → Outside P) :
    4*δ≤fourSum (fun r=>contacts P (W r).val)+fourSum (fun r=>contacts Q (W r).val)+
      fourSum (fun r=>outsideContacts (liftOutside P Q apart) (W r)) := by
  have row (r : Fin 4) : δ≤contacts P (W r).val+contacts Q (W r).val+
      outsideContacts (liftOutside P Q apart) (W r) := by
    rw [←ShortWindowDetours.two_path_degree_split G P Q apart (W r)]
    exact minimum (W r).val
  have first := row 0
  have second := row 1
  have third := row 2
  have last := row 3
  simp only [fourSum]
  omega

theorem split_order {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Fintype.card V=p+q+2+Fintype.card (Exterior P Q apart) := by
  have first := card_outside P
  have second := card_outside (liftOutside P Q apart)
  simp only [Fintype.card_eq_nat_card] at first second ⊢
  change Nat.card (Outside P)=q+1+Nat.card (Exterior P Q apart) at second
  omega

theorem exterior_rows {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (W : Fin 4 → Outside P) (r : Fin 4) :
    outsideContacts (liftOutside P Q apart) (W r)=
      Fintype.card {z : Exterior P Q apart // G.Adj (W r).val z.val.val} :=
  (ShortWindowDetours.exterior_contacts G P Q apart (W r)).trans Nat.card_eq_fintype_card

theorem consecutive_disjoint {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noDetour : ¬OutsideExtension P Q) (h : Nat) (room : h+3≤q)
    (i j : Fin 4) (consecutive : i.val+1=j.val) (z : Exterior P Q apart) :
    ¬(G.Adj (Q.vertex ⟨h+i.val,by have t:=i.isLt;omega⟩) z.val.val ∧
      G.Adj (Q.vertex ⟨h+j.val,by have t:=j.isLt;omega⟩) z.val.val) := by
  rintro ⟨one,two⟩
  have absent := ShortWindowDetours.no_lifted_extension P Q apart noDetour
  exact absent (CommonNeighborExtension.consecutive (edge := outsideEdge P)
    (fun _ _ edge=>edge.symm) (liftOutside P Q apart) z.val z.property
    ⟨h+i.val,by have t:=i.isLt;omega⟩ ⟨h+j.val,by have t:=j.isLt;omega⟩
    (by change h+i.val+1=h+j.val;omega)
    one.symm two.symm)

#print axioms contacts_total
#print axioms consecutive_disjoint

end Erdos556External.Even47DetourIncidence
