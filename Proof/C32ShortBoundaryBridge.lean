module
import all C36CoveredBridge
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.C32ShortBoundaryBridge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
set_option autoImplicit false
universe u

/-- In the exterior of a nonextendible path, a vertex outside the assigned rows
has a neighbor in an assigned row when the minimum degree pays for the path and
for every unassigned vertex. Connectivity then gives a one- or two-vertex bridge. -/
theorem find {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (P : Path G.Adj (p+1)) (absent : ¬Extends P)
    (left right : Outside P→Prop) (separate : ∀ z,left z → ¬right z)
    (leftVertex : ∃ z,left z) (rightVertex : ∃ z,right z)
    (budget : (p+2)/2+Nat.card {z // ¬left z ∧ ¬right z}≤δ)
    (noCross : ∀ u v,left u → right v → ¬G.Adj u.val v.val)
    (connected : (GraphPathComponents.outsideGraph G P).Connected) :
    (∃ a z b,left a ∧ (¬left z ∧ ¬right z) ∧ right b ∧ G.Adj a.val z.val ∧ G.Adj z.val b.val) ∨
    (∃ a z w b,left a ∧ (¬left z ∧ ¬right z) ∧ (¬left w ∧ ¬right w) ∧ right b ∧
      G.Adj a.val z.val ∧ G.Adj z.val w.val ∧ G.Adj w.val b.val) := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  have touched (z : Outside P) (noLeft : ¬left z) (noRight : ¬right z) :
      ∃ v,H.Adj z v ∧ (left v∨right v) := by
    by_contra! none
    let M := {v : Outside P // ¬left v ∧ ¬right v}
    let N := {v : Outside P // G.Adj z.val v.val}
    let send (v : N) : M := ⟨v.val,by
      have notAssigned := none v.val (show H.Adj z v.val from v.property)
      exact notAssigned⟩
    have enough := minimum z.val
    rw [degree_split P z.val] at enough
    change δ≤contacts P z.val+Fintype.card N at enough
    have capP := BicycleLengthBound.contacts_sparse G P absent z.val z.property
    let missing : M := ⟨z,noLeft,noRight⟩
    let encode : Option N → M := fun entry => entry.elim missing send
    have injective : Function.Injective encode := by
      rintro (_|v) (_|w) equal
      · rfl
      · have same : z=w.val := congrArg (fun x : M=>x.val) equal
        have edge : G.Adj z.val w.val.val := w.property
        rw [←same] at edge
        exact (G.irrefl edge).elim
      · have same : v.val=z := congrArg (fun x : M=>x.val) equal
        have edge : G.Adj z.val v.val.val := v.property
        rw [same] at edge
        exact (G.irrefl edge).elim
      exact congrArg some (Subtype.ext (congrArg (fun x : M=>x.val) equal))
    have capN := Fintype.card_le_of_injective encode injective
    rw [Fintype.card_option] at capN
    have price : (p+2)/2+Fintype.card M≤δ := by simpa only [Nat.card_eq_fintype_card] using budget
    omega
  exact C36CoveredBridge.exists_bridge H left right separate leftVertex rightVertex
    touched noCross connected

#print axioms find
end Erdos556External.C32ShortBoundaryBridge
