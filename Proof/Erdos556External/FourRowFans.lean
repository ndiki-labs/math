module
public meta import Lean.PrivateName
import all Erdos556External.TwoPathExtension
import Lean

/-! Private candidate supplier for the three-segment extension in r61,
Christian Hissibini. The four rows are the actual consecutive path vertices
and V is the actual exterior Z. A count recruits SIX distinct physical
common neighbours; no pair or witness family is supplied. The previously
checked four-set bound is reused, without enumerating graphs. -/
namespace Erdos556External.FourRowFans
open scoped Classical
universe u
set_option autoImplicit false

macro "fanFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

structure SixFan {V:Type u} (row:Fin 4 → V → Prop) where
  first:Fin 4
  second:Fin 4
  ordered:first.val < second.val
  witness:Fin 6 → V
  injective:Function.Injective witness
  firstEdges:∀k,row first (witness k)
  secondEdges:∀k,row second (witness k)

theorem recruit {V:Type u} [Fintype V] (row:Fin 4 → V → Prop)
    (dense:Fintype.card V+30 < Fintype.card {v // row 0 v}+
      Fintype.card {v // row 1 v}+Fintype.card {v // row 2 v}+
      Fintype.card {v // row 3 v}):Nonempty (SixFan row) := by
  classical
  let S:Fin 4 → Finset V:=fun i=>Finset.univ.filter (row i)
  have pair:∃i j:Fin 4,i.val < j.val ∧ 6 ≤ (S i∩S j).card := by
    by_contra absent
    have cap (i j:Fin 4) (ordered:i.val < j.val):(S i∩S j).card ≤ 5 := by
      by_contra large
      exact absent ⟨i,j,ordered,by omega⟩
    have c01:=cap 0 1 (by decide)
    have c02:=cap 0 2 (by decide)
    have c03:=cap 0 3 (by decide)
    have c12:=cap 1 2 (by decide)
    have c13:=cap 1 3 (by decide)
    have c23:=cap 2 3 (by decide)
    have count:=(fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
    have unionBound:(((S 0∪S 1)∪S 2)∪S 3).card ≤ Fintype.card V:=Finset.card_le_univ _
    have c0:=(fanFact% Erdos556External.TwoPathExtension.filter_card) (row 0)
    have c1:=(fanFact% Erdos556External.TwoPathExtension.filter_card) (row 1)
    have c2:=(fanFact% Erdos556External.TwoPathExtension.filter_card) (row 2)
    have c3:=(fanFact% Erdos556External.TwoPathExtension.filter_card) (row 3)
    change Fintype.card {v // row 0 v}=(S 0).card at c0
    change Fintype.card {v // row 1 v}=(S 1).card at c1
    change Fintype.card {v // row 2 v}=(S 2).card at c2
    change Fintype.card {v // row 3 v}=(S 3).card at c3
    omega
  obtain ⟨i,j,ordered,many⟩:=pair
  let X:={v:V // v∈S i∩S j}
  have size:Fintype.card X=(S i∩S j).card:=Fintype.card_of_subtype _ (fun _=>Iff.rfl)
  have enough:6 ≤ Fintype.card X:=by omega
  let e:=Fintype.equivFin X
  let pick:Fin 6 → X:=fun k=>e.symm ⟨k.val,by have h:=k.isLt;omega⟩
  have injective:Function.Injective (fun k=>(pick k).val) := by
    intro a b same
    have equal:pick a=pick b:=Subtype.ext same
    have indices:=congrArg Fin.val (e.symm.injective equal)
    exact Fin.ext indices
  have firstEdges:∀k,row i (pick k).val := by
    intro k
    have member:=(Finset.mem_inter.mp (pick k).property).1
    exact (Finset.mem_filter.mp member).2
  have secondEdges:∀k,row j (pick k).val := by
    intro k
    have member:=(Finset.mem_inter.mp (pick k).property).2
    exact (Finset.mem_filter.mp member).2
  exact ⟨⟨i,j,ordered,fun k=>(pick k).val,injective,firstEdges,secondEdges⟩⟩

#check recruit
#print axioms recruit
end Erdos556External.FourRowFans
