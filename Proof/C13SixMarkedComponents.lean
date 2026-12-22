module
public meta import Lean.PrivateName
import all C13SixTwelveRim
import all C13SixLightPairDebit

/-! Christian Hissibini, private. Keep every dense marked
piece and count the disjoint sets of vertices it charges. -/
namespace Erdos556External.C13SixMarkedComponents

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13CliqueTenRowLedger
open C13CliqueSixPathContacts (ends)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "markedRimComponent%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixMarkedEdges
    `Erdos556External.C13CliqueSixMarkedEdges.rim_component))

macro "markedStaysFree%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixMarkedEdges
    `Erdos556External.C13CliqueSixMarkedEdges.staysFree))

macro "markedMissing%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixRichDebit
    `Erdos556External.C13SixRichDebit.missing))

structure Pieces {n : Nat} (G : Graph n) (H : Finset (Fin n)) where
  count : Nat
  rich : Finset (Fin n)
  sub : rich⊆H
  size : rich.card=6*count
  edges : G.edgeCountIn H.toList≤2*H.card+3*count
  witness : ∀ x∈rich,∃ S⊆rich,S.card=6 ∧ 12≤G.edgeCountIn S.toList ∧ x∈S

theorem pack {n : Nat} (G : Graph n) (H : Finset (Fin n))
    (free : C13CliqueSixMarkedEdges.Free G H) : Nonempty (Pieces G H) := by
  classical
  revert free
  refine Finset.strongInductionOn (p:=fun H=>C13CliqueSixMarkedEdges.Free G H→Nonempty (Pieces G H)) H ?_
  intro S ih free
  by_cases empty : S=∅
  · subst S
    exact ⟨⟨0,∅,by simp,by simp,by simp [Graph.edgeCountIn],by simp⟩⟩
  by_cases sparse : ∃ x∈S,(row G S x).card≤2
  · obtain ⟨x,hx,small⟩ := sparse
    let R := S.erase x
    have sub : R⊆S := Finset.erase_subset _ _
    obtain ⟨D⟩ := ih R (Finset.erase_ssubset hx) ((markedStaysFree%) free sub)
    have key := (lowerDelete%) G S hx
    change G.edgeCountIn S.toList=G.edgeCountIn R.toList+(row G S x).card at key
    have width : R.card+1=S.card := Finset.card_erase_add_one hx
    have bound := D.edges
    exact ⟨⟨D.count,D.rich,D.sub.trans sub,D.size,by omega,D.witness⟩⟩
  push Not at sparse
  obtain ⟨A,inside,pos,small,closed⟩ := (markedRimComponent%) G S
    (Finset.nonempty_iff_ne_empty.mpr empty) free (fun _ h=>sparse _ h)
  let R := S\A
  have apart : Disjoint A R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : A∪R=S := Finset.union_sdiff_of_subset inside
  have width := Finset.card_union_of_disjoint apart
  rw [cover] at width
  have smaller : R⊂S := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset,fun eq=>by rw [eq] at width;omega⟩
  obtain ⟨D⟩ := ih R smaller ((markedStaysFree%) free Finset.sdiff_subset)
  have noCross : directed G A R=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    exact fun y hy=>ite_eq_right (closed x hx y hy)
  have key := (liveEdgeSplit%) G A R apart
  rw [cover,noCross,Nat.add_zero] at key
  have eA := C13CliqueNineShortBudget.edges_cap G A
  have eR := D.edges
  by_cases big : A.card=6 ∧ 12≤G.edgeCountIn A.toList
  · have incl : A∪D.rich⊆S := Finset.union_subset inside (D.sub.trans Finset.sdiff_subset)
    have sep := apart.mono_right D.sub
    have sz : (A∪D.rich).card=6*(D.count+1) := by
      rw [Finset.card_union_of_disjoint sep,big.1,D.size]
      omega
    have eCap : G.edgeCountIn A.toList≤15 := by rw [big.1] at eA;exact eA.trans (by decide)
    refine ⟨⟨D.count+1,A∪D.rich,incl,sz,by omega,?_⟩⟩
    intro x hx
    rcases Finset.mem_union.mp hx with old|rest
    · exact ⟨A,Finset.subset_union_left,big.1,big.2,old⟩
    obtain ⟨T,part,order,dense,xT⟩ := D.witness x rest
    exact ⟨T,part.trans Finset.subset_union_right,order,dense,xT⟩
  have eCap : G.edgeCountIn A.toList≤2*A.card := by
    by_cases eq : A.card=6
    · have weak : G.edgeCountIn A.toList<12 := Nat.lt_of_not_ge (fun h=>big ⟨eq,h⟩)
      omega
    have table : ∀ a : Fin 6,(RamseyC9.edgePairs a.val).length≤2*a.val := by decide +kernel
    exact eA.trans (table ⟨A.card,by omega⟩)
  exact ⟨⟨D.count,D.rich,D.sub.trans Finset.sdiff_subset,D.size,by omega,D.witness⟩⟩

theorem paid {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n} (M : Shortest G f 6) (long : 11≤M.length)
    (W : Finset (Fin n)) (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    let H := marked G f W
    ∃ D : Pieces G H,
      (∑ x∈W,(slots M x).card)+18*D.count≤3*W.card+4 := by
  classical
  intro H
  have sub : H⊆W := Finset.filter_subset _ _
  have free : C13CliqueSixMarkedEdges.Free G H := by
    intro x y
    rintro ⟨P⟩
    exact no_six M long out (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>sub (P.contained i)⟩⟩
  obtain ⟨D⟩ := pack G H free
  let R := W\D.rich
  have dW : D.rich⊆W := D.sub.trans sub
  have dis : Disjoint D.rich R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have covers : D.rich∪R=W := Finset.union_sdiff_of_subset dW
  have zero (x : Fin n) (hx : x∈D.rich) : (slots M x).card=0 := by
    obtain ⟨S,sD,six,large,xS⟩ := D.witness x hx
    obtain ⟨y,yS,⟨P⟩⟩ := C13SixTwelveRim.start G S six large xS
    have res := (markedMissing%) M long out off (D.sub hx)
      ⟨y,D.sub (sD yS),⟨⟨P.path,fun i=>dW (sD (P.contained i))⟩⟩⟩
    exact congrArg Finset.card res
  have exact := Finset.card_union_of_disjoint dis
  rw [covers,D.size] at exact
  have rows := C13SixFourExcess.paid M long R (fun x hx=>out x (Finset.mem_sdiff.mp hx).1)
    (fun x hx=>off x (Finset.mem_sdiff.mp hx).1)
  refine ⟨D,?_⟩
  rw [←covers,Finset.sum_union dis,Finset.sum_eq_zero zero,Nat.zero_add,covers]
  omega

#print axioms pack
#print axioms paid
end Erdos556External.C13SixMarkedComponents

