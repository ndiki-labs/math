module
import all C13CliqueNineAnchorHall
import all C13CliqueTenRowLedger

/-! Christian Hissibini, private. Split the attachment bill of a
nine-clique into first labels and the surplus on multiply attached vertices. -/
namespace Erdos556External.C13CliqueNineAttachmentCharge

open RamseyC12 C12CliqueExteriorPaths
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384

def bound (h : Nat) : Nat := min (7*h) (max (6*h) (4*h+9))

theorem cap {n : Nat} (G : Graph n) (f : Fin 9 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noTen : ¬∃ g : Fin 10 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    {x : Fin n} (outside : x∉Set.range f) : (attachments G f x).card≤8 := by
  classical
  by_contra! all
  have size : (attachments G f x).card=Fintype.card (Fin 9) := by
    have h := Finset.card_le_univ (attachments G f x)
    rw [Fintype.card_fin] at h ⊢
    omega
  have full := Finset.eq_univ_of_card _ size
  have adjacent (i : Fin 9) : G.adj x (f i)=true := attached (by rw [full];exact Finset.mem_univ _)
  let g : Fin 10→Fin n := Fin.lastCases x f
  have gLast : g (Fin.last 9)=x := by change Fin.lastCases x (⇑f) (Fin.last 9)=x;rw [Fin.lastCases_last]
  have gCast (a : Fin 9) : g a.castSucc=f a := by simp [g]
  have one : Function.Injective g := by
    intro a b same
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b => rw [gLast,gCast] at same;exact (outside ⟨b,same.symm⟩).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last => rw [gLast,gCast] at same;exact (outside ⟨a,same⟩).elim
      | cast b => rw [gCast,gCast] at same;exact congrArg Fin.castSucc (f.injective same)
  apply noTen
  refine ⟨⟨g,one⟩,?_⟩
  intro a b ne
  change G.adj (g a) (g b)=true
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (ne rfl).elim
    | cast b => rw [gLast,gCast];exact adjacent b
  | cast a =>
    induction b using Fin.lastCases with
    | last => rw [gLast,gCast,G.symm];exact adjacent a
    | cast b => rw [gCast,gCast];exact clique a b (fun eq=>ne (congrArg Fin.castSucc eq))

private theorem four {V : Type} [DecidableEq V] (S : Finset V) {z : V}
    (present : z∈S) (large : 4≤S.card) :
    ∃ f : Fin 4 ↪ V,f 0=z ∧ ∀ i,f i∈S := by
  classical
  have enough : 3≤(S.erase z).card := by rw [Finset.card_erase_of_mem present];omega
  obtain ⟨U,sub,eq⟩ := Finset.exists_subset_card_eq enough
  let lab : Fin 3 ≃ ↥U := (finCongr eq.symm).trans U.equivFin.symm
  let x : Fin 4→V := Fin.cases z (fun i=>(lab i).val)
  have start : x 0=z := rfl
  have tail (i : Fin 3) : x i.succ=(lab i).val := rfl
  have fresh (i : Fin 3) : (lab i).val≠z :=
    (Finset.mem_erase.mp (sub (lab i).property)).1
  have once : Function.Injective x := by
    intro i j equal
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => rw [start,tail] at equal;exact (fresh j equal.symm).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => rw [start,tail] at equal;exact (fresh i equal).elim
      | succ j => rw [tail,tail] at equal;exact congrArg Fin.succ (lab.injective (Subtype.ext equal))
  refine ⟨⟨x,once⟩,start,?_⟩
  intro i
  induction i using Fin.cases with
  | zero => exact present
  | succ i => exact Finset.mem_of_mem_erase (sub (lab i).property)

theorem paid {n : Nat} (G : Graph n) (f : Fin 9 ↪ Fin n) (S : Finset (Fin n))
    (outside : ∀ x∈S,x∉Set.range f)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noTen : ¬∃ g : Fin 10 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (avoid : ¬G.ContainsCycle 13) :
    let M := S.filter (fun x=>2≤(attachments G f x).card)
    (∑ x∈S,((attachments G f x).card-1))≤bound M.card := by
  classical
  intro M
  let att (z : Fin n) := (attachments G f z).card
  let D := M.filter (fun z=>6≤att z)
  have per (x : Fin n) (hx : x∈S) : att x≤8 := cap G f clique noTen (outside x hx)
  have subset : M⊆S := Finset.filter_subset _ _
  have mark (z : Fin n) : z∈M ↔ z∈S ∧ 2≤att z := Finset.mem_filter
  have whole : (∑ x∈S,(att x-1))=∑ x∈M,(att x-1) := by
    change (∑ x∈S,(att x-1))=∑ x∈S.filter (fun z=>2≤att z),(att x-1)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    split <;> omega
  have all : (∑ x∈M,(att x-1))≤7*M.card := by
    have h := Finset.sum_le_sum (s:=M) (fun x hx=>show att x-1≤7 by have := per x (subset hx);omega)
    simpa [Nat.mul_comm] using h
  rw [whole]
  unfold bound
  refine le_min all ?_
  by_cases many : 4≤D.card
  · have atMost (z : Fin n) (hz : z∈M) : att z≤7 := by
      by_contra! high
      have inD : z∈D := Finset.mem_filter.mpr ⟨hz,by omega⟩
      obtain ⟨x,atZero,all⟩ := four D inD many
      have clean (i : Fin 4) : x i∉Set.range f := outside _ (subset ((Finset.mem_filter.mp (all i)).1))
      have manyLabels (i : Fin 4) : 6≤att (x i) := (Finset.mem_filter.mp (all i)).2
      have eight : 8≤att (x 0) := by rwa [atZero]
      exact avoid (C13CliqueNineAnchorHall.closes G f clique x clean manyLabels eight)
    have h := Finset.sum_le_sum (s:=M) (fun x hx=>show att x-1≤6 by have := atMost x hx;omega)
    exact (show (∑ x∈M,(att x-1))≤6*M.card by simpa [Nat.mul_comm] using h).trans (Nat.le_max_left _ _)
  have slot (x : Fin n) (hx : x∈M) : att x-1≤4+(if x∈D then 3 else 0) := by
    by_cases heavy : x∈D
    · have := per x (subset hx)
      simp only [ite_eq_left heavy]
      omega
    have h : ¬6≤att x := fun e=>heavy (Finset.mem_filter.mpr ⟨hx,e⟩)
    rw [ite_eq_right heavy]
    omega
  have h := Finset.sum_le_sum (s:=M) slot
  have identify : M.filter (fun x=>x∈D)=D := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun hx=>⟨Finset.mem_of_mem_filter x hx,hx⟩⟩
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,←Finset.sum_filter,identify,
    Finset.sum_const,Nat.nsmul_eq_mul] at h
  exact (show (∑ x∈M,(att x-1))≤4*M.card+9 by omega).trans (Nat.le_max_right _ _)

#print axioms paid
end Erdos556External.C13CliqueNineAttachmentCharge
