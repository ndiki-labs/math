module
public meta import Lean.PrivateName
import all C13CliqueSevenHighSparsity
import all C13CliqueSevenShortExterior
import all C13CliqueEightRemainder

/-! Christian Hissibini, private. Rule out the short-return branch
at an actual seven-clique using the light and high attachment counts. -/
namespace Erdos556External.C13CliqueSevenShortBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSevenHighAnchors
open C13CliqueNineShortBudget C13CliqueTenRowLedger
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "c7Split%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

private def outsideMax (r g s : Nat) : Nat :=
  min (C13CliqueSevenShortExterior.cap r s)
    (if 6 ≤ g ∧ r-g ≤ 29 then (r-g)+C13CliqueEightRemainder.cap (r-g)
     else C13CliqueSevenShortExterior.cap r s)

private theorem numeric : ∀ b : Fin 50,38 ≤ b.val →
    ∀ g : Fin 43,g.val ≤ b.val-7 → ∀ s : Fin 43,s.val ≤ b.val-7-g.val →
      21+5*(b.val-7)+g.val+outsideMax (b.val-7) g.val s.val
        < C13OddRimBudget.manuscriptFloor b.val+4*s.val := by decide +kernel

theorem excludes {n : Nat} (G : Graph n) (lo : 38 ≤ n) (hi : n ≤ 49)
    (dense : C13OddRimBudget.manuscriptFloor n ≤ G.edgeCount)
    (two : (relation G).IsTwoConnected) (avoid : ¬G.ContainsCycle 13) (f : Fin 7 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noEight : ¬∃ g : Fin 8 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (noLong : ¬∃ k,5 ≤ k ∧ Nonempty (Route G f k)) : False := by
  classical
  let K := cliqueSet f
  let R := Kᶜ
  let a (x : Fin n) := (attachments G f x).card
  let B := highSet G f R
  let L := R.filter (fun x=>a x < 2)
  let T := R \ B
  have included : B⊆R := Finset.filter_subset _ _
  have tIncl : T⊆R := Finset.sdiff_subset
  have lIncl : L⊆T := by
    intro z hz
    have h := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨h.1,fun hz'=>by
      have exactSize : a z=6 := (Finset.mem_filter.mp hz').2
      omega⟩
  have covered : B∪T=R := Finset.union_sdiff_of_subset included
  have apart : Disjoint B T := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have xSize : K.card=7 := by simp [K,cliqueSet]
  have rSize : R.card=n-7 := by simp [R,Finset.card_compl,xSize]
  have tSize : T.card=R.card-B.card := by
    have count := Finset.card_union_of_disjoint apart
    rw [covered] at count
    omega
  have openR (z : Fin n) (hz : z∈R) : z∉Set.range f := by simpa [R,K,in_clique] using hz
  have point (z : Fin n) (hz : z∈R) :
      a z+(if z∈L then 4 else 0) ≤ 5+(if z∈B then 1 else 0) := by
    have cap : a z ≤ 6 := att_cap G f clique noEight (openR z hz)
    have iffL : z∈L ↔ a z < 2 := Finset.mem_filter.trans ⟨And.right,fun h=>⟨hz,h⟩⟩
    have iffB : z∈B ↔ a z=6 := Finset.mem_filter.trans ⟨And.right,fun h=>⟨hz,h⟩⟩
    by_cases low : a z < 2
    · rw [ite_eq_left (iffL.mpr low)]
      split <;> omega
    rw [ite_eq_right (fun h=>low (iffL.mp h))]
    by_cases maxed : a z=6
    · rw [ite_eq_left (iffB.mpr maxed)]
      omega
    rw [ite_eq_right (fun h=>maxed (iffB.mp h))]
    omega
  have costs := Finset.sum_le_sum (s:=R) point
  have sel (D : Finset (Fin n)) (subset : D⊆R) : R.filter (fun z=>z∈D)=D := by
    ext z
    exact Finset.mem_filter.trans ⟨And.right,fun h=>⟨subset h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at costs
  rw [sel B included,sel L (lIncl.trans tIncl)] at costs
  have contactEq := clique_cut G f R
  change directed G R K=(∑ z∈R,a z) at contactEq
  rw [←contactEq] at costs
  have exterior := C13CliqueSevenShortExterior.paid G f R openR two noLong
  change G.edgeCountIn R.toList ≤ C13CliqueSevenShortExterior.cap R.card L.card at exterior
  have variant : G.edgeCountIn R.toList ≤ outsideMax R.card B.card L.card := by
    unfold outsideMax
    apply le_min exterior
    split
    · rename_i use
      have qualifies : 6 ≤ (highSet G f R).card := use.1
      have none : directed G B B=0 := by
        unfold directed
        apply Finset.sum_eq_zero
        intro x hx
        apply Finset.sum_eq_zero
        intro y hy
        exact ite_eq_right (C13CliqueSevenHighSparsity.stable G f R openR clique avoid qualifies hx hy)
      have zB := diagonal G B
      rw [none] at zB
      have rowBound (z : Fin n) (hz : z∈T) : (row G B z).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨xB,zx⟩ := Finset.mem_filter.mp hx
        obtain ⟨yB,zy⟩ := Finset.mem_filter.mp hy
        exact C13CliqueSevenHighSparsity.neighbor G f R openR clique avoid qualifies xB yB
          (tIncl hz) (Finset.mem_sdiff.mp hz).2 ((G.symm _ _).trans zx) zy
      have cross := Finset.sum_le_sum (s:=T) rowBound
      rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cross
      have breaks := (c7Split%) G B T apart
      rw [covered,symmetric G B T] at breaks
      have rem := C13CliqueEightRemainder.paid G T (by omega) avoid
      change G.edgeCountIn T.toList ≤ C13CliqueEightRemainder.cap T.card at rem
      rw [←tSize]
      omega
    exact exterior
  have smallK := edges_cap G K
  rw [xSize] at smallK
  have cliqueEdge : G.edgeCountIn K.toList ≤ 21 := smallK.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ inK inR=>(Finset.mem_compl.mp inR) inK)
  have coverK : K∪R=Finset.univ := Finset.union_compl _
  have split := (c7Split%) G K R kR
  rw [coverK,symmetric G K R] at split
  have full : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    apply G.edgeCountIn_perm
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr (by simp)
  rw [full] at split
  have sBound := Finset.card_le_card lIncl
  have gBound := Finset.card_le_card included
  have arithmetic := numeric ⟨n,by omega⟩ lo ⟨B.card,by omega⟩
    (by change B.card ≤ n-7;omega) ⟨L.card,by omega⟩ (by change L.card ≤ n-7-B.card;omega)
  change 21+5*(n-7)+B.card+outsideMax (n-7) B.card L.card
    < C13OddRimBudget.manuscriptFloor n+4*L.card at arithmetic
  rw [←rSize] at arithmetic
  omega

#print axioms excludes
end Erdos556External.C13CliqueSevenShortBudget
