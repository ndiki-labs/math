module
public meta import Lean.PrivateName
import all Erdos556External.ThreeSegmentFan
import Lean

/-! Private necessary consumer, Christian Hissibini. Source134/odd137:
the six witnesses live in the full complement of P and Q. If Q has no
one/two-edge extension outside P, their real exterior neighbourhoods are
disjoint. All short detours use previously checked physical constructors.
This consumer does not claim recruitment without ThreeSegmentFan. -/
namespace Erdos556External.ShortWindowDetours
open SimpleGraph Erdos556.OddWindows PathExtension
open TwoPathExtension (Outside outsideEdge liftOutside OutsideExtension)
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "outsideFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem no_lifted_extension {V:Type u} {edge:V → V → Prop} {p q:Nat}
    (P:Path edge (p+1)) (Q:Path edge (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (absent:¬OutsideExtension P Q):¬Extends (liftOutside P Q apart) := by
  intro extended
  exact absent ((outsideFact% Erdos556External.TwoPathExtension.from_lifted_extension) P Q apart extended)

/-- Exact degree decomposition at every physical vertex outside P. -/
theorem two_path_degree_split {V:Type u} [Fintype V] {p q:Nat} (G:SimpleGraph V)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (x:Outside P):TwoPathExtension.degree G.Adj x.val=
      PathDoubleSweep.contacts P x.val+PathDoubleSweep.contacts Q x.val+
      TwoPathExtension.outsideContacts (liftOutside P Q apart) x := by
  classical
  have first:=TwoPathExtension.degree_split P x.val
  have second:=TwoPathExtension.degree_split (liftOutside P Q apart) x
  have physical:TwoPathExtension.outsideContacts P x.val=
      TwoPathExtension.degree (outsideEdge P) x:=Fintype.card_congr (Equiv.refl _)
  have onQ:PathDoubleSweep.contacts (liftOutside P Q apart) x=
      PathDoubleSweep.contacts Q x.val:=Fintype.card_congr (Equiv.refl _)
  rw [physical] at first
  rw [onQ] at second
  omega

/-- The count uses all of the second complement, independent of instances. -/
theorem exterior_contacts {V:Type u} [Fintype V] {p q:Nat} (G:SimpleGraph V)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (x:Outside P):TwoPathExtension.outsideContacts (liftOutside P Q apart) x=
      Nat.card {z:Exterior P Q apart // G.Adj x.val z.val.val} := by
  classical
  dsimp only [TwoPathExtension.outsideContacts,outsideEdge]
  exact @Fintype.card_eq_nat_card _ _

theorem neighbourhoods_disjoint {V:Type u} {p q:Nat} (G:SimpleGraph V)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (k:Nat) (room:k+3 ≤ q) (B:Path G.Adj 4)
    (positions:∀r:Fin 4,B.vertex r=Q.vertex ⟨k+r.val,by have h:=r.isLt;omega⟩)
    (fan:FourRowFans.SixFan (fun r (z:Exterior P Q apart)=>G.Adj (B.vertex r) z.val.val))
    (absent:¬OutsideExtension P Q) (a b:Fin 6) (different:a≠b) (z:Exterior P Q apart):
    ¬(G.Adj (fan.witness a).val.val z.val.val ∧ G.Adj (fan.witness b).val.val z.val.val) := by
  let T:=liftOutside P Q apart
  have noLift:¬Extends T:=no_lifted_extension P Q apart absent
  let i:Fin (q+1):=⟨k+fan.first.val,by have h:=fan.first.isLt;omega⟩
  let j:Fin (q+1):=⟨k+fan.second.val,by have h:=fan.second.isLt;omega⟩
  have ordered:i.val < j.val := by
    have h:=fan.ordered
    dsimp only [i,j]
    omega
  have close:j.val ≤ i.val+3 := by
    have h:=fan.first.isLt
    have h':=fan.second.isLt
    dsimp only [i,j]
    omega
  have first (r:Fin 6):outsideEdge P (fan.witness r).val (T.vertex i) := by
    change G.Adj (fan.witness r).val.val (Q.vertex i)
    have edge:=fan.firstEdges r
    rw [positions fan.first] at edge
    exact edge.symm
  have last (r:Fin 6):outsideEdge P (fan.witness r).val (T.vertex j) := by
    change G.Adj (fan.witness r).val.val (Q.vertex j)
    have edge:=fan.secondEdges r
    rw [positions fan.second] at edge
    exact edge.symm
  intro common
  by_cases adjacent:i.val+1=j.val
  · exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ h=>h.symm) T
      (fan.witness a).val (fan.witness a).property i j adjacent (first a) (last a))
  · have separate:(fan.witness a).val≠(fan.witness b).val :=
      fun same=>different (fan.injective (Subtype.ext same))
    exact noLift (CommonNeighborExtension.via_common (edge:=outsideEdge P) (fun _ _ h=>h.symm) (fun _ h=>G.irrefl h)
      T (fan.witness a).val (fan.witness b).val z.val separate
      (fan.witness a).property (fan.witness b).property z.property
      common.1 common.2.symm i j (by omega) close (first a) (last b))

theorem neighbourhoods_card_bound {V:Type u} [Fintype V] {p q:Nat} (G:SimpleGraph V)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (k:Nat) (room:k+3 ≤ q) (B:Path G.Adj 4)
    (positions:∀r:Fin 4,B.vertex r=Q.vertex ⟨k+r.val,by have h:=r.isLt;omega⟩)
    (fan:FourRowFans.SixFan (fun r (z:Exterior P Q apart)=>G.Adj (B.vertex r) z.val.val))
    (absent:¬OutsideExtension P Q):
    (∑r:Fin 6,Fintype.card {z:Exterior P Q apart // G.Adj (fan.witness r).val.val z.val.val}) ≤
      Fintype.card (Exterior P Q apart) := by
  classical
  let Z:=Exterior P Q apart
  let D:=Σr:Fin 6,{z:Z // G.Adj (fan.witness r).val.val z.val.val}
  let f:D → Z:=fun z=>z.2.val
  have injective:Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ same
    change u.val=v.val at same
    by_cases indices:a=b
    · subst b
      have equal:u=v:=Subtype.ext same
      cases equal
      rfl
    · have first:G.Adj (fan.witness a).val.val u.val.val.val:=u.property
      have last:G.Adj (fan.witness b).val.val u.val.val.val:=by rw [same];exact v.property
      exact False.elim (neighbourhoods_disjoint G P Q apart k room B positions fan absent a b indices
        u.val ⟨first,last⟩)
  have bound:=Fintype.card_le_of_injective f injective
  simpa only [D,Z,Fintype.card_sigma] using bound

#check neighbourhoods_disjoint
#print axioms neighbourhoods_disjoint
#check neighbourhoods_card_bound
#print axioms neighbourhoods_card_bound
end Erdos556External.ShortWindowDetours
