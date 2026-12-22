module
import all Erdos556External.BipartiteGRSReduction
import all Erdos556.Statement
import Mathlib.Data.Fintype.EquivFin

/-! Christian Hissibini. The unbalanced GRS case uses a spanning
cycle on the chosen high-degree side of an actual restriction.
The external cycle theorem remains an explicit mathematical premise. -/
namespace Erdos556External.BipartiteJacksonConsumer

open SimpleGraph Erdos556.OddWindows
open BipartiteDisconnectedGRS (Part)
open BipartiteGRSReduction (population)
open scoped Classical
set_option autoImplicit false
universe u

def HasCycle {V : Type u} (G : SimpleGraph V) (n : Nat) : Prop :=
  ∃ order : Fin n → V, Function.Injective order ∧
    ∀ i, G.Adj (order i) (order (Erdos556.next i))

/-- The part of Jackson 1981 actually used. The degree requirement is
on the entire first side and the second side has at most 2k−2 vertices. -/
def CoveringCycles : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → Bool), (∀ x y,G.Adj x y → part x≠part y) →
    ∀ a b k : Nat, population part false=a → population part true=b →
    2≤a → a≤k → k≤b → b≤2*k-2 →
    (∀ x,part x=false → k≤G.degree x) → HasCycle G (2*a)

private theorem open_cycle {V : Type u} {G : SimpleGraph V} {n : Nat} (cycle : HasCycle G n) :
    Nonempty (Path G.Adj n) := by
  obtain ⟨vertices,injective,rim⟩ := cycle
  refine ⟨⟨vertices,injective,?_⟩⟩
  intro i
  have next : Erdos556.next (⟨i.val,by have := i.isLt;omega⟩ : Fin n) =
      ⟨i.val+1,by have := i.isLt;omega⟩ := by
    apply Fin.ext
    change (i.val+1)%n=i.val+1
    exact Nat.mod_eq_of_lt (by have := i.isLt;omega)
  simpa only [next] using rim ⟨i.val,by have := i.isLt;omega⟩

/-- Recruit c+1 vertices of the larger side and all of the smaller
side. The chosen vertices keep their full actual degree. -/
theorem unbalanced_step {c : Nat} (positive : 0<c) (jackson : CoveringCycles.{u}) :
    BipartiteGRSReduction.UnbalancedStep.{u} c := by
  intro V _ _ G _ part proper _ smaller limit order absent
  classical
  by_contra none
  have high (x : V) (right : part x=true) : c+1≤G.degree x := by
    by_contra insufficient
    exact none ⟨x,right,by omega⟩
  have enough : c+1≤Fintype.card (Part part true) := by
    have size : c+1≤population part true := by omega
    simpa only [population,Nat.card_eq_fintype_card] using size
  obtain ⟨pick⟩ : Nonempty (Fin (c+1) ↪ Part part true) :=
    Function.Embedding.nonempty_iff_card_le.2 (by simpa only [Fintype.card_fin] using enough)
  let f : Fin (c+1) ↪ V :=
    ⟨fun i => (pick i).val,fun _ _ eq => pick.injective (Subtype.ext eq)⟩
  have picked (i : Fin (c+1)) : part (f i)=true := (pick i).property
  let keep : Set V := {x | part x=false ∨ x ∈ Set.range f}
  let H := G.induce keep
  let side (x : keep) := !part x.val
  have crossed (x y : keep) (edge : H.Adj x y) : side x≠side y := by
    intro same
    have apart := proper x.val y.val edge
    cases hx : part x.val <;> cases hy : part y.val <;> simp_all [side,hx,hy]
  have selected {x : keep} (hx : side x=false) : x.val ∈ Set.range f := by
    rcases x.property with original | chosen
    · simp [side,original] at hx
    · exact chosen
  let labelledHigh : Fin (c+1) ↪ Part side false := {
    toFun := fun i => ⟨⟨f i,.inr ⟨i,rfl⟩⟩,by simp [side,picked]⟩
    inj' := fun _ _ eq => f.injective (congrArg (fun x : Part side false => x.val.val) eq) }
  have filled : Function.Surjective labelledHigh := by
    intro x
    obtain ⟨i,first⟩ := selected x.property
    exact ⟨i,Subtype.ext (Subtype.ext first)⟩
  have highCount : population side false=c+1 := by
    change Nat.card (BipartiteDisconnectedGRS.Part side false)=c+1
    rw [← Nat.card_congr (Equiv.ofBijective labelledHigh ⟨labelledHigh.injective,filled⟩)]
    simp
  let lowEquiv : Part side true ≃ Part part false := {
    toFun := fun x => ⟨x.val.val,by
      have h := x.property
      change (!(part x.val.val))=true at h
      cases px : part x.val.val <;> simp_all⟩
    invFun := fun x => ⟨⟨x.val,.inl x.property⟩,by simp [side,x.property]⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl }
  have lowCount : population side true=population part false := Nat.card_congr lowEquiv
  have minimum (x : keep) (atHigh : side x=false) : c+1≤H.degree x := by
    have sourceSide : part x.val=true := by
      change (!(part x.val))=false at atHigh
      cases px : part x.val <;> simp_all
    let preserve (y : G.neighborSet x.val) : H.neighborSet x := by
      have different := proper x.val y.val y.property
      have low : part y.val=false := by cases py : part y.val <;> simp_all
      exact ⟨⟨y.val,.inl low⟩,y.property⟩
    have oneToOne : Function.Injective preserve := by
      intro y z same
      exact Subtype.ext (congrArg (fun w : H.neighborSet x => w.val.val) same)
    have retained := Fintype.card_le_of_injective preserve oneToOne
    simp only [card_neighborSet_eq_degree] at retained
    exact (high x.val sourceSide).trans retained
  have witnessed := jackson keep H side crossed (c+1) (population part false) (c+1)
    highCount lowCount (by omega) (by omega) (by omega) (by omega) minimum
  obtain ⟨P⟩ := open_cycle witnessed
  have keepPath : Nonempty (Path H.Adj (2*c+2)) := by
    simpa only [show 2*(c+1)=2*c+2 by omega] using Nonempty.intro P
  apply absent
  obtain ⟨Q⟩ := keepPath
  exact ⟨{
    vertex := fun i => (Q.vertex i).val
    injective := fun _ _ same => Q.injective (Subtype.ext same)
    step := fun i => Q.step i }⟩

#check unbalanced_step
#print axioms unbalanced_step

end Erdos556External.BipartiteJacksonConsumer
