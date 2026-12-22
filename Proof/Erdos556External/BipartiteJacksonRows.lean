module
import all Erdos556External.BipartiteJacksonCyclePositions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

/-! Christian Hissibini. The native neighbour rows of the prescribed
side, their genuine degree counts, and the first real four-cycle. -/
namespace Erdos556External.BipartiteJacksonRows

open SimpleGraph Erdos556 BipartiteJacksonConsumer
open BipartiteDisconnectedGRS (Part)
open scoped Classical
set_option autoImplicit false
universe u

noncomputable def row {V : Type u} [Fintype V] {part : V → Bool} (G : SimpleGraph V)
    (x : Part part false) : Finset (Part part true) :=
  Finset.univ.filter fun y => G.Adj x.val y.val

@[simp] theorem mem_row {V : Type u} [Fintype V] {part : V → Bool} (G : SimpleGraph V)
    (x : Part part false) (y : Part part true) :
    y∈row G x ↔ G.Adj x.val y.val := by simp [row]

theorem row_count {V : Type u} [Fintype V] {part : V → Bool} (G : SimpleGraph V)
    [DecidableRel G.Adj] (proper : ∀ x y,G.Adj x y → part x≠part y) (x : Part part false) :
    (row G x).card=G.degree x.val := by
  classical
  let realised : ↥(row G x) ≃ G.neighborSet x.val :=
    { toFun := fun y => ⟨y.val.val,(mem_row G x y.val).1 y.property⟩
      invFun := fun y =>
        let target : Part part true :=
          ⟨y.val,by
            cases h : part y.val
            · exact False.elim (proper _ _ y.property (x.property.trans h.symm))
            · rfl⟩
        ⟨target,(mem_row G x target).2 y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have count := Fintype.card_congr realised
  rwa [Fintype.card_coe,card_neighborSet_eq_degree] at count

theorem common_two {V : Type u} [Fintype V] {part : V → Bool} (G : SimpleGraph V)
    [DecidableRel G.Adj] (proper : ∀ x y,G.Adj x y → part x≠part y)
    {k : Nat} (upper : 2+Fintype.card (Part part true)≤2*k)
    (high : ∀ x : Part part false,k≤G.degree x.val) (x y : Part part false) :
    2≤(row G x∩row G y).card := by
  classical
  have count := Finset.card_union_add_card_inter (row G x) (row G y)
  have diff := Finset.card_le_univ (row G x∪row G y)
  rw [row_count G proper,row_count G proper] at count
  have one := high x
  have two := high y
  omega

/-- Realise the first four-cycle using two different common neighbours. -/
theorem seed {V : Type u} [Fintype V] {part : V → Bool} (G : SimpleGraph V)
    [DecidableRel G.Adj] (proper : ∀ x y,G.Adj x y → part x≠part y)
    {k : Nat} (upper : 2+Fintype.card (Part part true)≤2*k)
    (high : ∀ x : Part part false,k≤G.degree x.val)
    (many : 2≤Nat.card (Part part false)) : HasCycle G 4 := by
  classical
  let all : Finset (Part part false) := Finset.univ
  have count : 2≤all.card := by
    simpa only [all,Finset.card_univ,←Nat.card_eq_fintype_card] using many
  obtain ⟨x,inX⟩ := Finset.card_pos.1 (by omega : 0<all.card)
  have erased := Finset.card_erase_of_mem inX
  obtain ⟨x',secondX⟩ := Finset.card_pos.1 (by omega : 0<(all.erase x).card)
  have differentX : x≠x' := (Finset.mem_erase.1 secondX).1.symm
  let common := row G x∩row G x'
  have two : 2≤common.card := common_two G proper upper high x x'
  obtain ⟨y,inY⟩ := Finset.card_pos.1 (by omega : 0<common.card)
  have card := Finset.card_erase_of_mem inY
  obtain ⟨y',second⟩ := Finset.card_pos.1 (by omega : 0<(common.erase y).card)
  obtain ⟨differentY,inY'⟩ := Finset.mem_erase.1 second
  obtain ⟨xy,x'y⟩ := Finset.mem_inter.1 inY
  obtain ⟨xy',x'y'⟩ := Finset.mem_inter.1 inY'
  have Xdiff : x.val≠x'.val := fun h => differentX (Subtype.ext h)
  have Ydiff : y.val≠y'.val := fun h => differentY (Subtype.ext h.symm)
  have aside (a : Part part false) (b : Part part true) : a.val≠b.val := by
    intro same
    have impossible := congrArg part same
    rw [a.property,b.property] at impossible
    contradiction
  have xyEdge := (mem_row G x y).1 xy
  have x'yEdge := (mem_row G x' y).1 x'y
  have xy'Edge := (mem_row G x y').1 xy'
  have x'y'Edge := (mem_row G x' y').1 x'y'
  let C : Fin 4 → V := ![y.val,x.val,y'.val,x'.val]
  refine ⟨C,?_,?_⟩
  · intro i j same
    fin_cases i <;> fin_cases j <;>
      simp_all [C,Xdiff,Ydiff,Ne.symm Xdiff,Ne.symm Ydiff,aside x y,aside x y',
        aside x' y,aside x' y',Ne.symm (aside x y),Ne.symm (aside x y'),
        Ne.symm (aside x' y),Ne.symm (aside x' y')]
  · intro i
    fin_cases i
    · simpa [C,Erdos556.next] using xyEdge.symm
    · simpa [C,Erdos556.next] using xy'Edge
    · simpa [C,Erdos556.next] using x'y'Edge.symm
    · simpa [C,Erdos556.next] using x'yEdge

#check row_count
#print axioms row_count
#check seed
#print axioms seed

end Erdos556External.BipartiteJacksonRows
