module
import all C12CliqueHereditaryCut

/-! Christian Hissibini, private. The hereditary cut retains a
certificate-derived bound on the actual edges inside a skeleton. -/
namespace Erdos556External.C12SkeletonHereditaryCut

open RamseyC12 C12CliqueExteriorPaths C12CliqueCutPacking
open scoped BigOperators
set_option autoImplicit false

theorem cut_with_inner (n : Fin 46) (r paid inner : Nat) (haveSpace : 1≤r ∧ r<n.val)
    (budget : inner+ceiling (n.val-r)+paid≤ceiling n.val) (G : Graph n.val)
    (minimal : MinimalAbove ceiling G) (f : Fin r→Fin n.val) (once : Function.Injective f)
    (inside : (G.induced f once).edgeCount ≤ inner) :
    paid < ∑ x∈outside f,(attachments G f x).card := by
  classical
  let Q := (List.finRange r).map f
  let R := (List.finRange n.val).filter (fun x=>decide (x∈outside f))
  have qSize : Q.length=r := by simp [Q]
  have qOnce : Q.Nodup := (List.nodup_finRange _).map once
  have rOnce : R.Nodup := (List.nodup_finRange _).filter _
  have isQ (x : Fin n.val) : x∈Q ↔ x∈Set.range f := by
    simp [Q,List.mem_map,Set.mem_range]
  have isR (x : Fin n.val) : x∈R ↔ x∈outside f := by simp [R]
  have nonQ (x : Fin n.val) : x∈outside f ↔ x∉Q := by
    rw [isQ]
    simp [C12CliqueCutPacking.outside]
  have disjoint (x : Fin n.val) (hx : x∈R) (y : Fin n.val) (hy : y∈Q) : x≠y :=
    fun eq=>(nonQ x).mp ((isR x).mp hx) (eq.symm ▸ hy)
  have joined : (R++Q).Nodup := List.nodup_append.mpr ⟨rOnce,qOnce,disjoint⟩
  have perm : (R++Q).Perm (List.finRange n.val) := by
    apply (List.perm_ext_iff_of_nodup joined (List.nodup_finRange _)).mpr
    intro x
    simp only [List.mem_append,List.mem_finRange,iff_true,isR,nonQ]
    exact em' (x∈Q)
  have rSize : R.length=n.val-r := by
    have total := perm.length_eq
    rw [List.length_append,qSize,List.length_finRange] at total
    omega
  have exterior : R.toFinset=outside f := Finset.ext (fun x=>List.mem_toFinset.trans (isR x))
  have row (x : Fin n.val) : (attachments G f x).card=G.degreeIn Q x := by
    change (attachments G f x).card=((List.finRange r).map f).countP (G.adj x)
    rw [List.countP_map]
    have count := (List.nodup_finRange r).card_eq_countP (P := fun a=>G.adj x (f a)=true)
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
  have inQ := inside
  rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced] at inQ
  change G.edgeCountIn Q ≤ inner at inQ
  have inR := minimal_list_bound G minimal R rOnce (by omega : R.length<n.val)
  have split := G.edgeCountIn_append R Q
  rw [G.edgeCountIn_perm perm,G.edgeCountIn_finRange] at split
  have above := minimal.1
  rw [sum]
  rw [rSize] at inR
  omega


#print axioms cut_with_inner

end Erdos556External.C12SkeletonHereditaryCut
