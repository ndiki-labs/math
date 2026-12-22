module
public meta import Lean.PrivateName
import all C5ContactPatternCertificate
import all C5ZeroEdgeAttachments

namespace Erdos556External.C5ContactPatternGraph

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodBudget
open C5ContactPatternCertificate
set_option autoImplicit false

macro "contactCycle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

structure Layout {n : Nat} (G : Graph n) (v : Fin n) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  cover : zeroRows G v = {a,b,c}
  abEdge : (relation G).Adj a b
  bcEdge : (relation G).Adj b c

namespace Layout

variable {n : Nat} {G : Graph n} {v : Fin n} (Z : Layout G v)

def key (x : Fin n) : Nat :=
  (G.adj x Z.a).toNat + 2*(G.adj x Z.b).toNat + 4*(G.adj x Z.c).toNat

def triangle : Bool := G.adj Z.a Z.c

theorem key_bound (x : Fin n) : Z.key x < 8 := by
  unfold key
  cases G.adj x Z.a <;> cases G.adj x Z.b <;> cases G.adj x Z.c <;> decide

@[simp] theorem hit_a (x : Fin n) : hit (Z.key x) 0 = G.adj x Z.a := by
  unfold key hit
  cases G.adj x Z.a <;> cases G.adj x Z.b <;> cases G.adj x Z.c <;> decide

@[simp] theorem hit_b (x : Fin n) : hit (Z.key x) 1 = G.adj x Z.b := by
  unfold key hit
  cases G.adj x Z.a <;> cases G.adj x Z.b <;> cases G.adj x Z.c <;> decide

@[simp] theorem hit_c (x : Fin n) : hit (Z.key x) 2 = G.adj x Z.c := by
  unfold key hit
  cases G.adj x Z.a <;> cases G.adj x Z.b <;> cases G.adj x Z.c <;> decide

theorem count (x : Fin n) : contacts (Z.key x) = G.degreeIn (zeroRows G v).toList x := by
  rw [Z.cover]
  have perm : ({Z.a,Z.b,Z.c} : Finset (Fin n)).toList.Perm [Z.a,Z.b,Z.c] := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by simp [Z.ab,Z.ac,Z.bc])).mpr ?_
    intro y
    simp
  unfold RamseyC12.Graph.degreeIn
  rw [perm.countP_eq]
  simp only [contacts, Z.hit_a, Z.hit_b, Z.hit_c]
  cases ha : G.adj x Z.a <;> cases hb : G.adj x Z.b <;> cases hc : G.adj x Z.c <;>
    simp [ha,hb,hc]

theorem not_closes (avoid : ¬ G.ContainsCycle 5) {x y : Fin n}
    (xP : x ∈ exterior G v \ zeroRows G v) (yP : y ∈ exterior G v \ zeroRows G v) (xy : x ≠ y) :
    closes Z.triangle (Z.key x) (Z.key y) = false := by
  classical
  let H := relation G
  have aZ : Z.a ∈ zeroRows G v := by rw [Z.cover]; simp
  have bZ : Z.b ∈ zeroRows G v := by rw [Z.cover]; simp
  have cZ : Z.c ∈ zeroRows G v := by rw [Z.cover]; simp
  have absent (a b c : Fin n) (aZero : a ∈ zeroRows G v) (bZero : b ∈ zeroRows G v)
      (cZero : c ∈ zeroRows G v) (ac : a ≠ c) (bc : b ≠ c) (ab : H.Adj a b) :
      ¬ (H.Adj x c ∧ H.Adj y c ∧
        ((H.Adj x a ∧ H.Adj y b) ∨ (H.Adj x b ∧ H.Adj y a))) := by
    have split (p z : Fin n) (hp : p ∈ exterior G v \ zeroRows G v) (hz : z ∈ zeroRows G v) :
        p ≠ z := fun eq => (Finset.mem_sdiff.mp hp).2 (eq.symm ▸ hz)
    rintro ⟨xc,yc,⟨xa,yb⟩ | ⟨xb,ya⟩⟩
    · exact avoid ((contactCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
        G a b y c x ab (H.symmetric yb) yc (H.symmetric xc) xa
        (split y a yP aZero).symm ac bc (split x b xP bZero).symm xy.symm)
    · exact avoid ((contactCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
        G a b x c y ab (H.symmetric xb) xc (H.symmetric yc) ya
        (split x a xP aZero).symm ac bc (split y b yP bZero).symm xy)
  apply Bool.eq_false_of_not_eq_true
  intro bad
  simp only [closes, edgeCloses, edgeConflict, Z.hit_a, Z.hit_b, Z.hit_c,
    Bool.and_eq_true, Bool.or_eq_true] at bad
  rcases bad with (first | second) | ⟨third, last⟩
  · exact absent Z.a Z.b Z.c aZ bZ cZ Z.ac Z.bc Z.abEdge ⟨first.1.1, first.1.2, first.2⟩
  · exact absent Z.b Z.c Z.a bZ cZ aZ Z.ab.symm Z.ac.symm Z.bcEdge ⟨second.1.1, second.1.2, second.2⟩
  · exact absent Z.a Z.c Z.b aZ cZ bZ Z.ab Z.bc.symm third ⟨last.1.1, last.1.2, last.2⟩

theorem conflict_disjoint (avoid : ¬ G.ContainsCycle 5) {x y : Fin n} (xy : x ≠ y)
    (linked : conflict Z.triangle (Z.key x) (Z.key y) = true) :
    Disjoint (row G v x) (row G v y) := by
  let H := relation G
  have aZ : Z.a ∈ zeroRows G v := by rw [Z.cover]; simp
  have bZ : Z.b ∈ zeroRows G v := by rw [Z.cover]; simp
  have cZ : Z.c ∈ zeroRows G v := by rw [Z.cover]; simp
  have opposite (a b : Fin n) (aZero : a ∈ zeroRows G v) (bZero : b ∈ zeroRows G v)
      (ab : H.Adj a b) (support : (H.Adj x a ∧ H.Adj y b) ∨ (H.Adj x b ∧ H.Adj y a)) :
      Disjoint (row G v x) (row G v y) := by
    apply Finset.disjoint_left.mpr
    intro u ux uy
    rcases support with ⟨xa,yb⟩ | ⟨xb,ya⟩
    · exact xy (C5ZeroEdgeAttachments.coincides_of_shared_anchor G v avoid aZero bZero
        ux uy ab (H.symmetric xa) (H.symmetric yb))
    · exact xy (C5ZeroEdgeAttachments.coincides_of_shared_anchor G v avoid bZero aZero
        ux uy (H.symmetric ab) (H.symmetric xb) (H.symmetric ya))
  simp only [conflict, edgeConflict, Z.hit_a, Z.hit_b, Z.hit_c,
    Bool.and_eq_true, Bool.or_eq_true] at linked
  rcases linked with (first | second) | ⟨third,last⟩
  · exact opposite Z.a Z.b aZ bZ Z.abEdge first
  · exact opposite Z.b Z.c bZ cZ Z.bcEdge second
  · exact opposite Z.a Z.c aZ cZ third last

end Layout
end Erdos556External.C5ContactPatternGraph

#print axioms Erdos556External.C5ContactPatternGraph.Layout.conflict_disjoint
#print axioms Erdos556External.C5ContactPatternGraph.Layout.not_closes
