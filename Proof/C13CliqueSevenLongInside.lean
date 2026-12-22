module
public meta import Lean.PrivateName
import all C13CliqueSevenNearLedger
import all C13CliqueSevenCoreBudget
import all C13CliqueSevenLongNumbers

/-! Christian Hissibini, private. The scalar ledger for the exterior
of the long return is paid by the induced graph on the actual vertices. -/
namespace Erdos556External.C13CliqueSevenLongInside

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSevenNearLedger
open C13CliqueSevenPathContacts (ends)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13CliqueTenRowLedger (row directed_rows)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

macro "splitLongInside%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

noncomputable def marked (G : Graph n) (f : Fin 7 ↪ Fin n) (W : Finset (Fin n)) :=
  W.filter (fun x=>2≤(attachments G f x).card)

theorem no_marked_path (M : Shortest G f 5) (long : 11≤M.length)
    {W : Finset (Fin n)} (out : ∀ z∈W,z∉Set.range f)
    {k : Nat} (lo : 5≤k) (hi : k≤10)
    {x y : Fin n} (hx : x∈marked G f W) (hy : y∈marked G f W) :
    ¬Nonempty (On (relation G) k x y (↑W : Set (Fin n))) := by
  rintro ⟨P⟩
  have lMany := (Finset.mem_filter.mp hx).2
  have rLive : 0<(attachments G f y).card := by have := (Finset.mem_filter.mp hy).2;omega
  obtain ⟨a,b,distinct,first,last⟩ := distinct_labels lMany rLive
  have check := M.minimal k lo ⟨x,y,a,b,distinct,first,last,P.path,fun i=>out _ (P.contained i)⟩
  omega

theorem near_disjoint (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    Disjoint (marked G f W) (nearSet M W) := by
  apply Finset.disjoint_left.mpr
  intro x h z
  have one := small_near M long W out off z
  have two := (Finset.mem_filter.mp h).2
  omega

theorem both_empty (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (both : ends M=2) : (nearSet M W).card=0 := by
  have all : 2≤(attachments G f M.route.x).card ∧ 2≤(attachments G f M.route.y).card := by
    unfold ends at both
    split at both <;> split at both <;> omega
  unfold nearSet
  rw [unavailable_left M long W out off all.2,unavailable_right M long W out off all.1]
  simp

theorem near_subset (M : Shortest G f 5) (W : Finset (Fin n)) : nearSet M W⊆W :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem paid (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex)
    (room : W.card≤30) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn W.toList≤C13CliqueSevenLongNumbers.inside W.card (marked G f W).card
      (ends M) (nearSet M W).card := by
  classical
  let H := marked G f W
  let L := W\H
  let U := removed M W
  let A := L\U
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have aL : A⊆L := Finset.sdiff_subset
  have hL : Disjoint H L :=
    Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have lSize : L.card=W.card-H.card := by
    have tally := Finset.card_union_of_disjoint hL
    rw [cover] at tally
    omega
  have uL : U⊆L := by
    intro x hx
    have inNear := removed_subset M W hx
    exact Finset.mem_sdiff.mpr ⟨near_subset M W inNear,fun mark=>
      Finset.disjoint_left.mp (near_disjoint M long W out off) mark inNear⟩
  have aSize : A.card=L.card-U.card := Finset.card_sdiff_of_subset uL
  let budget := C13CliqueSevenLongNumbers.active W.card H.card (ends M) (nearSet M W).card
  have roomA : A.card≤budget := by
    have count := count_removed M long W out off
    change (nearSet M W).card≤U.card+C13CliqueSevenLongNumbers.exceptions (ends M) (nearSet M W).card at count
    change A.card≤W.card-H.card-((nearSet M W).card -
      C13CliqueSevenLongNumbers.exceptions (ends M) (nearSet M W).card)
    omega
  have cut : directed G H L=directed G H A := by
    rw [directed_rows,directed_rows]
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    ext y
    constructor
    · intro h
      obtain ⟨hy,adj⟩ := Finset.mem_filter.mp h
      have away : y∉U := fun hyU=>
        removed_no_marked_contact M long W out off hyU (hW hx)
          (Finset.mem_filter.mp hx).2 ((G.symm _ _).trans adj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy,away⟩,adj⟩
    intro h
    obtain ⟨hy,adj⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨aL hy,adj⟩
  have five : C13CliqueSevenCoreContacts.FreeFive G H L := by
    intro x hx y hy
    rw [cover]
    exact no_marked_path M long out (by decide) (by decide) hx hy
  have six : C13CliqueSevenBipartiteCore.Free G H A := by
    intro x hx y hy
    rintro ⟨P⟩
    exact no_marked_path M long out (by decide : 5≤6) (by decide) hx hy ⟨⟨P.path,
      fun i=>by
        have edge := Finset.union_subset_union (Finset.Subset.refl H) aL (P.contained i)
        exact cover ▸ edge⟩⟩
  have solo : C13CliqueSevenMarkedEdges.Free G H := by
    intro x y
    rintro ⟨P⟩
    exact five x (head_mem P) y (tail_mem P) ⟨⟨P.path,fun i=>Finset.mem_union_left L (P.contained i)⟩⟩
  have paidH := C13CliqueSevenMarkedEdges.paid G H solo
  have capSub {S : Finset (Fin n)} (sub : S⊆W) :
      G.edgeCountIn S.toList≤C13CliqueSevenLongNumbers.cap S.card :=
    C13CliqueSevenRemainder.paid G S ((Finset.card_le_card sub).trans room) avoid
  have paidL := capSub lW
  have cuts := C13CliqueSevenBipartiteCore.asymmetric G H A (hL.mono (Finset.Subset.refl H) aL) six
  have trivialCut : directed G H A≤H.card*A.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card (Finset.filter_subset (fun y=>G.adj x y=true) A))).trans_eq
      (by simp)
  obtain ⟨V,vA,t,th,tc,stable,empty,bill⟩ := C13CliqueSevenCoreBudget.paid G H L A hL aL five six
  let L' := L\V
  have vL := vA.trans aL
  have prim : Disjoint V L' :=
    Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have tile : V∪L'=L := Finset.union_sdiff_of_subset vL
  have l'Size : L'.card=L.card-V.card := Finset.card_sdiff_of_subset vL
  have stableBound : G.edgeCountIn L.toList≤C13CliqueSevenLongNumbers.cap (L.card-V.card)+V.card*(L.card-V.card) := by
    have split := (splitLongInside%) G V L' prim
    rw [tile] at split
    have zero : directed G V V=0 := by
      unfold directed
      exact Finset.sum_eq_zero (fun x hx=>Finset.sum_eq_zero (fun y hy=>ite_eq_right (stable x hx y hy)))
    rw [diagonal] at zero
    have cost := capSub ((Finset.sdiff_subset : L'⊆L).trans lW)
    have edges : directed G V L'≤V.card*L'.card := by
      rw [directed_rows]
      exact (Finset.sum_le_sum (s:=V) (fun x (_ : x∈V)=>Finset.card_le_card (Finset.filter_subset (fun y=>G.adj x y=true) L'))).trans_eq
        (by simp)
    change G.edgeCountIn L'.toList≤C13CliqueSevenLongNumbers.cap L'.card at cost
    rw [l'Size] at cost edges
    omega
  have cores := C13CliqueSevenLongNumbers.core_pays ((Finset.card_le_card vA).trans roomA) th tc empty
    (show G.edgeCountIn H.toList+directed G H A+9*t≤4*H.card+2*budget+V.card by omega)
    paidL stableBound
  have split := (splitLongInside%) G H L hL
  rw [cover,cut] at split
  unfold C13CliqueSevenLongNumbers.inside
  apply le_min (capSub (Finset.Subset.refl W))
  apply le_min
  · have cut1 := trivialCut.trans (Nat.mul_le_mul_left _ roomA)
    have cut2 : directed G H A≤2*H.card+3*budget := by omega
    have caps := le_min cut1 cut2
    change G.edgeCountIn W.toList≤C13CliqueSevenLongNumbers.cap (W.card-H.card)+2*H.card+
      min (H.card*budget) (2*H.card+3*budget)
    rw [←lSize]
    omega
  change G.edgeCountIn W.toList≤C13CliqueSevenLongNumbers.coreMax H.card (W.card-H.card) budget
  rw [←lSize]
  omega

#print axioms paid
end Erdos556External.C13CliqueSevenLongInside
