module
import all C12SevenCliqueCutPacking
import all C12SevenCliqueWithEar

/-! Christian Hissibini, private. The hereditary edge budget forces
a four-edge ear at a seven-clique, which the exterior count excludes. -/
namespace Erdos556External.C12SevenCliqueExclusion

open RamseyC12 C12SevenCliquePaths C12SevenCliqueCutPacking
open scoped BigOperators
set_option autoImplicit false

private theorem numeric_cut :
    ∀ n : Fin 46,36≤n.val → 21+ceiling (n.val-7)+(n.val-7)≤ceiling n.val := by decide +kernel

private theorem cut_lower (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (f : Fin 7→Fin n.val) (once : Function.Injective f) :
    (outside f).card < ∑ x∈outside f,(attachments G f x).card := by
  classical
  let Q := (List.finRange 7).map f
  let R := (List.finRange n.val).filter (fun x=>decide (x∈outside f))
  have qSize : Q.length=7 := by simp [Q]
  have qOnce : Q.Nodup := (List.nodup_finRange _).map once
  have rOnce : R.Nodup := (List.nodup_finRange _).filter _
  have isQ (x : Fin n.val) : x∈Q ↔ x∈Set.range f := by
    simp [Q,List.mem_map,Set.mem_range]
  have isR (x : Fin n.val) : x∈R ↔ x∈outside f := by simp [R]
  have nonQ (x : Fin n.val) : x∈outside f ↔ x∉Q := by
    rw [isQ]
    simp [C12SevenCliqueCutPacking.outside]
  have disjoint (x : Fin n.val) (hx : x∈R) (y : Fin n.val) (hy : y∈Q) : x≠y :=
    fun eq=>(nonQ x).mp ((isR x).mp hx) (eq.symm ▸ hy)
  have joined : (R++Q).Nodup := List.nodup_append.mpr ⟨rOnce,qOnce,disjoint⟩
  have perm : (R++Q).Perm (List.finRange n.val) := by
    apply (List.perm_ext_iff_of_nodup joined (List.nodup_finRange _)).mpr
    intro x
    simp only [List.mem_append,List.mem_finRange,iff_true,isR,nonQ]
    exact em' (x∈Q)
  have rSize : R.length=n.val-7 := by
    have total := perm.length_eq
    rw [List.length_append,qSize,List.length_finRange] at total
    omega
  have exterior : R.toFinset=outside f := Finset.ext (fun x=>List.mem_toFinset.trans (isR x))
  have card : (outside f).card=R.length := exterior ▸ (List.toFinset_card_of_nodup rOnce)
  have row (x : Fin n.val) : (attachments G f x).card=G.degreeIn Q x := by
    change (attachments G f x).card=((List.finRange 7).map f).countP (G.adj x)
    rw [List.countP_map]
    have count := (List.nodup_finRange 7).card_eq_countP (P := fun a=>G.adj x (f a)=true)
    have test : (fun b=>decide (G.adj x (f b)=true))=G.adj x ∘ f := by
      funext b
      change decide (G.adj x (f b)=true)=G.adj x (f b)
      cases G.adj x (f b) <;> rfl
    rw [test] at count
    simpa [attachments] using count
  have sum : ∑ x∈outside f,(attachments G f x).card=G.cutCount R Q := by
    simp_rw [row]
    rw [←exterior,List.sum_toFinset _ rOnce]
    rfl
  have inQ := G.edgeCountIn_le_pairBudget Q
  rw [qSize,show pairBudget 7=21 by decide] at inQ
  have inR := minimal_list_bound G minimal R rOnce (by omega : R.length<n.val)
  have split := G.edgeCountIn_append R Q
  rw [G.edgeCountIn_perm perm,G.edgeCountIn_finRange] at split
  have above := minimal.1
  have budget := numeric_cut n large
  rw [card,rSize,sum]
  rw [rSize] at inR
  omega

private theorem attachment_ceiling (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (f : Fin 7→Fin n.val) (once : Function.Injective f)
    (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true)
    (x : Fin n.val) (outsideX : x∈outside f) : (attachments G f x).card≤6 := by
  classical
  by_contra! many
  have full : attachments G f x=Finset.univ := by
    apply Finset.eq_univ_of_card
    have atMost : (attachments G f x).card≤7 := Finset.card_le_univ _
    simp
    omega
  have sees (i : Fin 7) : G.adj x (f i)=true := attached (by rw [full];exact Finset.mem_univ i)
  have off := outside_spec.mp outsideX
  let g : Fin 8→Fin n.val := Fin.lastCases x f
  have last : g (Fin.last 7)=x := Fin.lastCases_last
  have before (i : Fin 7) : g i.castSucc=f i := Fin.lastCases_castSucc i
  have gOnce : Function.Injective g := by
    intro i j eq
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · exact False.elim (off _ (by simpa only [last,before] using eq))
    · exact False.elim (off _ (by simpa only [last,before] using eq.symm))
    exact congrArg Fin.castSucc (once (by simpa only [before] using eq))
  have edges (i j : Fin 8) (distinct : i≠j) : G.adj (g i) (g j)=true := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (distinct rfl).elim
    · rw [last,before]
      exact sees _
    · rw [last,before,G.symm]
      exact sees _
    rw [before,before]
    exact clique _ _ (fun eq=>distinct (congrArg Fin.castSucc eq))
  exact C12LargeCliqueExclusion.excludes_large_clique n large G minimal avoid
    8 (by decide) g gOnce edges

theorem excludes_seven_clique (n : Fin 46) (large : 36≤n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (avoid : ¬ContainsC12 G)
    (f : Fin 7→Fin n.val) (once : Function.Injective f)
    (clique : ∀ i j,i≠j → G.adj (f i) (f j)=true) : False := by
  have existsEar : Nonempty (C12CliqueEar.Ear G f 3 (by decide)) := by
    by_contra absent
    have up := cut_bound G minimal large (by omega) f once clique avoid absent
      (attachment_ceiling n large G minimal avoid f once clique)
    exact (Nat.not_le_of_gt (cut_lower n large G minimal f once)) up
  obtain ⟨B⟩ := existsEar
  exact C12SevenCliqueWithEar.excludes_with_four_ear n large G minimal avoid f once clique B

set_option pp.fullNames true in
#check @excludes_seven_clique
#print axioms excludes_seven_clique

end Erdos556External.C12SevenCliqueExclusion
