module
public meta import Lean.PrivateName
import all Erdos556External.LowDeficitRemainder
import all Erdos556External.ShortRemainderAttachments

/-! Christian Hissibini, private. The same three attachment closures
only need paths and common neighbours for the two selected ends.
Here these are the low-deficit ends of the real remainder. -/
namespace Erdos556External.LowDeficitAttachments

open Erdos556 RamseyC9 LayerRoutes BipartiteLayerTransport Erdos556.OddWindows
open LowDeficitRemainder
open scoped Classical
set_option autoImplicit false

macro "attachmentFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortRemainderAttachments name.getId))

theorem physical_good {N m : Nat} (colour : Erdos556.EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (xs : List (Fin N)) (distinct : xs.Nodup) (length : xs.length=2*m)
    (large : 15≤m)
    (minimum : ∀ a∈xs,11≤(colourGraph colour symmetric c).degreeIn xs a)
    (few : (xs.filter (fun v=>decide (bad (colourGraph colour symmetric c) m xs v))).length≤7) :
    ∀ x∈xs,∀ y∈xs,x≠y → ¬bad (colourGraph colour symmetric c) m xs x →
      ¬bad (colourGraph colour symmetric c) m xs y →
      Nonempty (Route (fun a b => colour a b=c) xs (2*m-1) x y) ∧
        ∃ z∈xs,colour x z=c ∧ colour y z=c ∧ z≠x ∧ z≠y := by
  classical
  let V := {v : Fin N // v∈xs}
  obtain ⟨size,ore⟩ := prescribed_good
    (colourGraph colour symmetric c) xs distinct length large minimum few
  have order : Fintype.card V=2*m := (ActualCoreComponents.family_order xs distinct).trans length
  intro x hx y hy different lowX lowY
  let a : V := ⟨x,hx⟩
  let b : V := ⟨y,hy⟩
  obtain ⟨⟨P⟩,z,xa,ya⟩ := ore a b (fun same => different (congrArg Subtype.val same)) lowX lowY
  let label : Fin ((2*m-1)+1) → Fin (Fintype.card V) := fun i => ⟨i.val,by have := i.isLt;omega⟩
  have injective : Function.Injective label :=
    fun _ _ same => Fin.ext (congrArg (fun k : Fin (Fintype.card V) => k.val) same)
  refine ⟨⟨{
    path := {
      vertex := fun i => (P.vertex (label i)).val
      injective := fun _ _ same => injective (P.vertex.injective (Subtype.ext same))
      step := by
        intro i
        have bound : i.val<2*m-1 := i.isLt
        let next : Fin ((2*m-1)+1) := ⟨i.val+1,Nat.succ_lt_succ bound⟩
        exact (P.edge i.val (label next).isLt).2 }
    starts := congrArg Subtype.val P.starts
    ends := by
      change (P.vertex (label ⟨2*m-1,by omega⟩)).val=y
      have lastLabel : label ⟨2*m-1,by omega⟩=⟨Fintype.card V-1,by omega⟩ := by
        apply Fin.ext
        change 2*m-1=Fintype.card V-1
        omega
      rw [lastLabel]
      exact congrArg Subtype.val P.ends
    inside := fun i => (P.vertex (label i)).property }⟩,
    z.val,z.property,xa.2,ya.2,xa.1.symm,ya.1.symm⟩

theorem independent_good_attached {N m cutoff : Nat} (large : 6≤m)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (sides : Bool→List (Fin N)) (rest : List (Fin N))
    (apart : ∀ v∈rest,v∉pool sides)
    (paths : ExactPaths (fun u v => colour u v=c) sides cutoff (2*m-1)) (room : cutoff≤2*m-3)
    (absence : ¬MonochromaticCycle (2*m+1) colour)
    (good : Fin N → Prop)
    (ore : ∀ x∈rest,∀ y∈rest,x≠y → good x → good y →
      Nonempty (Route (fun a b => colour a b=c) rest (2*m-1) x y) ∧
        ∃ z∈rest,colour x z=c ∧ colour y z=c ∧ z≠x ∧ z≠y) :
    ∀ x∈rest,∀ y∈rest,x≠y → good x → good y →
      (∃ i a,a∈sides i ∧ colour x a=c) →
      (∃ j b,b∈sides j ∧ colour y b=c) →
      colour x y≠c := by
  intro x hx y hy xy goodX goodY first last col
  obtain ⟨i,a,ai,xa⟩ := first
  obtain ⟨j,b,bj,yb⟩ := last
  have inPool (k : Bool) (v : Fin N) (member : v∈sides k) : v∈pool sides := by
    cases k
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ member
  have aInside := inPool i a ai
  have bInside := inPool j b bj
  obtain ⟨⟨Q⟩,z,hz,yToZ,xToZ,zNeY,zNeX⟩ := ore y hy x hx xy.symm goodY goodX
  by_cases same : a=b
  · subst b
    exact absence ((attachmentFact% Erdos556External.ShortRemainderAttachments.common_anchor) (by omega : 2≤m) Q (fun member => apart a member aInside)
      ((sym _ _).trans yb) xa)
  by_cases equalSide : i=j
  · obtain ⟨P⟩ := paths i j a ai b bj same (2*m-2) (by omega) (by omega)
      (by simp only [parity,equalSide,if_true];omega)
    have route : Nonempty (Route (fun u v => colour u v=c) rest 1 y x) :=
      (attachmentFact% Erdos556External.ShortRemainderAttachments.single_edge) hy hx xy.symm ((sym _ _).trans col)
    obtain ⟨short⟩ := route
    exact absence ((attachmentFact% Erdos556External.ShortRemainderAttachments.across_shores) sym c P short aInside bInside same apart xa yb (by omega) (by omega))
  obtain ⟨P⟩ := paths i j a ai b bj same (2*m-3) room (by omega)
    (by simp only [parity,if_neg equalSide];omega)
  have route : Nonempty (Route (fun u v => colour u v=c) rest 2 y x) :=
    (attachmentFact% Erdos556External.ShortRemainderAttachments.two_edges) hy hz hx zNeY.symm xy.symm zNeX yToZ ((sym _ _).trans xToZ)
  obtain ⟨short⟩ := route
  exact absence ((attachmentFact% Erdos556External.ShortRemainderAttachments.across_shores) sym c P short aInside bInside same apart xa yb (by omega) (by omega))

#print axioms physical_good
#print axioms independent_good_attached

end Erdos556External.LowDeficitAttachments
