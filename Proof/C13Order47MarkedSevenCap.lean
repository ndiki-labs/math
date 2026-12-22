module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13Order45TuranReturn
import all C13SmallCliqueMarkedPathBound

/-! Christian Hissibini, private. The marked graph without a seven-edge
path or a six-clique has at least two edges of slack in the path bound. -/
namespace Erdos556External.C13Order47MarkedSevenCap

open RamseyC12 C13CliqueTenRowLedger C13PartitionEdgeLedger
open C13SmallCliqueMarkedPathBound (Free)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

macro "pathComponent%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SmallCliqueMarkedPathBound name.getId))

theorem paid {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (free : Free G S 7)
    (noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true) :
    G.edgeCountIn S.toList≤3*S.card-2 := by
  classical
  let claim (T : Finset (Fin n)) := Free G T 7→G.edgeCountIn T.toList≤3*T.card-2
  suffices claim S from this free
  refine Finset.strongInductionOn (p:=claim) S ?_
  intro T ih hFree
  have subFree {U : Finset (Fin n)} (sub : U⊆T) : Free G U 7 := by
    rintro x y ⟨P⟩
    exact hFree x y ⟨⟨P.path,fun i=>sub (P.contained i)⟩⟩
  by_cases empty : T=∅
  · simp [claim,empty,Graph.edgeCountIn]
  by_cases smallDegree : ∃ x∈T,(row G T x).card≤3
  · obtain ⟨z,hz,dz⟩ := smallDegree
    let R := T.erase z
    have sub : R⊆T := Finset.erase_subset _ _
    have count : R.card+1=T.card := Finset.card_erase_add_one hz
    have cover : ({z} : Finset (Fin n))∪R=T := by rw [Finset.singleton_union,Finset.insert_erase hz]
    by_cases only : R=∅
    · rw [only,Finset.union_empty] at cover
      simp [claim,←cover,Graph.edgeCountIn,Graph.degreeIn]
    have start : 1≤R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr only)
    have rem := ih R (Finset.erase_ssubset hz) (subFree sub)
    have sep : Disjoint ({z} : Finset (Fin n)) R := Finset.disjoint_left.mpr (by
      intro x hx hr
      obtain rfl := Finset.mem_singleton.mp hx
      exact (Finset.notMem_erase _ _) hr)
    have tally := (liveEdgeSplit%) G {z} R sep
    rw [cover,directed_rows,Finset.sum_singleton] at tally
    have small : G.edgeCountIn ({z} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    have rowCap : (row G R z).card≤(row G T z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ sub)
    change G.edgeCountIn R.toList≤3*R.card-2 at rem
    change G.edgeCountIn T.toList≤3*T.card-2
    omega
  push Not at smallDegree
  obtain ⟨A,inside,positive,size,closed⟩ :=
    (pathComponent% Erdos556External.C13SmallCliqueMarkedPathBound.component)
      G T (Finset.nonempty_iff_ne_empty.mpr empty) (by decide : 1≤7)
      hFree (fun x hx=>by have := smallDegree x hx;omega)
  let R := T\A
  have cover : A∪R=T := Finset.union_sdiff_of_subset inside
  have sep : Disjoint A R := Finset.disjoint_left.mpr (fun _ h hr=>(Finset.mem_sdiff.mp hr).2 h)
  have count := Finset.card_union_of_disjoint sep
  rw [cover] at count
  have ext := C13SmallCliqueMarkedPathBound.paid G R (by decide : 1≤7)
    (subFree Finset.sdiff_subset)
  have tally := (liveEdgeSplit%) G A R sep
  rw [cover] at tally
  have zero : directed G A R=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    exact ite_eq_right (closed x hx y hy)
  have turan := C13Order45TuranReturn.inducedCap (r:=5) G A noSix
  have table : ∀ i : Fin 8,SimpleGraph.turanNumber i.val 5≤3*i.val-2 := by
    simp only [SimpleGraph.turanNumber_eq]
    decide +kernel
  have inner := table ⟨A.card,by omega⟩
  change SimpleGraph.turanNumber A.card 5≤3*A.card-2 at inner
  change G.edgeCountIn T.toList≤3*T.card-2
  omega

#print axioms paid
end Erdos556External.C13Order47MarkedSevenCap
