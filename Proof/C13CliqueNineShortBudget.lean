module
import all C13CliqueThreeEdgeBudget
import all C13CliqueNineAttachmentCharge
import all C13OddRimBudget

/-! Christian Hissibini, private. With no exterior return of length
three or more, the actual exterior of a nine-clique is too sparse. -/
namespace Erdos556External.C13CliqueNineShortBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenRowLedger
open C12ShortCircumference (relation edge_count)
open C13CliqueNineAttachmentCharge (bound paid)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384

noncomputable def cliqueSet {n size : Nat} (f : Fin size ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map f

theorem in_clique {n size : Nat} (f : Fin size ↪ Fin n) (x : Fin n) :
    x∈cliqueSet f ↔ x∈Set.range f := by simp [cliqueSet,Set.mem_range]

theorem edges_cap {n : Nat} (G : Graph n) (S : Finset (Fin n)) :
    G.edgeCountIn S.toList≤(RamseyC9.edgePairs S.card).length := by
  obtain ⟨g,once,eq⟩ := G.induced_from_list S.toList S.nodup_toList
  rw [←eq,←edge_count]
  have count : (relation (G.induced g once)).edgeCount≤(RamseyC9.edgePairs S.toList.length).length :=
    List.countP_le_length
  exact count.trans_eq (congrArg (fun k=>(RamseyC9.edgePairs k).length) (Finset.length_toList S))

theorem clique_cut {n size : Nat} (G : Graph n) (f : Fin size ↪ Fin n) (S : Finset (Fin n)) :
    directed G S (cliqueSet f)=∑ z∈S,(attachments G f z).card := by
  rw [directed_rows]
  exact Finset.sum_congr rfl (fun z _=>by rw [cliqueSet,by_image];rfl)

theorem attachment_count {n : Nat} (G : Graph n) (f : Fin 9 ↪ Fin n) (S : Finset (Fin n))
    (clean : ∀ x∈S,x∉Set.range f)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noTen : ¬∃ g : Fin 10 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (avoid : ¬G.ContainsCycle 13) :
    directed G S (cliqueSet f)≤
      (S.filter (fun z=>0<(attachments G f z).card)).card+
        bound (S.filter (fun z=>2≤(attachments G f z).card)).card := by
  have normal (z : Fin n) :
      (attachments G f z).card=(if 0<(attachments G f z).card then 1 else 0)+
        ((attachments G f z).card-1) := by split <;> omega
  have sum : (∑ z∈S,(attachments G f z).card) = ∑ z∈S,
      ((if 0<(attachments G f z).card then 1 else 0)+((attachments G f z).card-1)) :=
    Finset.sum_congr rfl (fun z _=>normal z)
  rw [clique_cut,sum,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  exact Nat.add_le_add_left (paid G f S clean clique noTen avoid) _

private theorem both_gaps : ∀ b : Fin 50,38≤b.val →
    let r:=b.val-9
    36+3*r-2+bound (r-1)<C13OddRimBudget.manuscriptFloor b.val ∧
    36+2*r+bound r<C13OddRimBudget.manuscriptFloor b.val := by decide +kernel

private theorem bound_mono : Monotone bound := by
  intro x y order
  unfold bound
  exact min_le_min (Nat.mul_le_mul_left _ order) (max_le_max
    (Nat.mul_le_mul_left _ order) (Nat.add_le_add_right (Nat.mul_le_mul_left _ order) _))

theorem excludes {n : Nat} (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (two : (relation G).IsTwoConnected) (avoid : ¬G.ContainsCycle 13) (f : Fin 9 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noTen : ¬∃ g : Fin 10 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (noLong : ¬∃ k,3≤k ∧ Nonempty (Route G f k)) : False := by
  let K := cliqueSet f
  let R := Kᶜ
  let M := R.filter (fun z=>2≤(attachments G f z).card)
  have Ksize : K.card=9 := by simp [K,cliqueSet]
  have Rsize : R.card+9=n := by simp [R,Finset.card_compl,Ksize];omega
  have clean (x : Fin n) (hx : x∈R) : x∉Set.range f := by
    simpa [R,K,in_clique] using hx
  have split : Disjoint K R := Finset.disjoint_left.mpr (by
    intro x hx hx'
    exact (Finset.mem_compl.mp hx') hx)
  have covers : K∪R=Finset.univ := Finset.union_compl _
  have tally := quad G K R ∅ ∅ split (by simp) (by simp) (by simp) (by simp) (by simp) (by simpa using covers)
  simp [directed,Graph.edgeCountIn] at tally
  have total : G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn R.toList+directed G R K := by
    rw [directed_rows]
    exact tally
  have inside : G.edgeCountIn K.toList≤36 := by
    have t := edges_cap G K
    rw [Ksize] at t
    exact t.trans (by decide +kernel)
  have attach := attachment_count G f R clean clique noTen avoid
  have base : (R.filter (fun z=>0<(attachments G f z).card)).card≤R.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  change directed G R K≤(R.filter _).card+bound M.card at attach
  have gap := both_gaps ⟨n,by omega⟩ lo
  change 36+3*(n-9)-2+bound ((n-9)-1)<C13OddRimBudget.manuscriptFloor n ∧
    36+2*(n-9)+bound (n-9)<C13OddRimBudget.manuscriptFloor n at gap
  have r : R.card=n-9 := by omega
  rw [←r] at gap
  by_cases all : M=R
  · have free : ¬Nonempty (Route G f 3) := fun h=>noLong ⟨3,by decide,h⟩
    have marked (x : Fin n) (hx : x∈R) : 2≤(attachments G f x).card :=
      (Finset.mem_filter.mp (show x∈M from all.symm ▸ hx)).2
    have outside := C13NoFourPathBudget.edge_cap G R
      (C13CliqueThreeEdgeBudget.marked_noFour G f R clean marked free)
    rw [all] at attach
    omega
  have marks : M.card<R.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,all⟩)
  have extra := bound_mono (show M.card≤R.card-1 by omega)
  have outside := C13CliqueThreeEdgeBudget.short_exterior G f (by decide) R clean two noLong
  omega

#print axioms excludes
end Erdos556External.C13CliqueNineShortBudget
