module
import all C12CliqueExteriorPaths
import all C12ShortestRimBudget

/-! Christian Hissibini, private. Edge and degree accounting on the
indexed path and attachment rows used in the clique exclusion. -/
namespace Erdos556External.C13CliqueEdgeLedger

open RamseyC12 C12CliqueExteriorPaths
set_option autoImplicit false

theorem degree_row {n m : Nat} (G : Graph n) (f : Fin m→Fin n) (x : Fin n) :
    G.degreeIn ((List.finRange m).map f) x=(attachments G f x).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_map]
  have count := (List.nodup_finRange m).card_eq_countP (P:=fun i=>G.adj x (f i)=true)
  have eq : (fun i=>decide (G.adj x (f i)=true))=G.adj x∘f := by
    funext i
    change decide (G.adj x (f i)=true)=G.adj x (f i)
    cases G.adj x (f i) <;> rfl
  rw [eq] at count
  simpa [attachments] using count.symm

theorem narrow {m : Nat} (S : Finset (Fin m))
    (spread : ∀ i∈S,∀ j∈S,i.val≤j.val+2) : S.card≤3 := by
  classical
  by_cases empty : S=∅
  · simp [empty]
  have populated := Finset.nonempty_iff_ne_empty.mpr empty
  let lo := S.min' populated
  have loMem : lo∈S := Finset.min'_mem _ _
  have included : S.image Fin.val⊆Finset.Icc lo.val (lo.val+2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have lower : lo.val ≤ i.val := Finset.min'_le _ _ hi
    exact Finset.mem_Icc.mpr ⟨lower,spread i hi lo loMem⟩
  have count := Finset.card_le_card included
  rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at count
  omega

theorem sum_cap {α : Type} (L : List α) (weight : α→Nat) (b : Nat)
    (cap : ∀ x∈L,weight x≤b) : (L.map weight).sum≤b*L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have head := cap x List.mem_cons_self
    have tail := ih (fun y hy=>cap y (List.mem_cons_of_mem _ hy))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.add_comm _ b] using Nat.add_le_add head tail

theorem two_times {n : Nat} (G : Graph n) (S : List (Fin n)) :
    2*G.edgeCountIn S=(S.map (G.degreeIn S)).sum := by
  have doubled := G.weighted_degree_sum S (fun _=>1)
  have scale := pairSum_mul S 2 (fun u v=>if G.adj u v then 1 else 0)
  have agree : (fun u v=>if G.adj u v then (1:Nat)+1 else 0)=
      (fun u v=>2*(if G.adj u v then 1 else 0)) := by
    funext u v
    cases G.adj u v <;> decide
  change pairSum S (fun u v=>if G.adj u v then (1:Nat)+1 else 0)=
    (S.map (fun u=>1*G.degreeIn S u)).sum at doubled
  rw [agree,scale,←G.edgeCountIn_pairSum] at doubled
  simpa only [Nat.one_mul] using doubled

#print axioms degree_row
#print axioms narrow
#print axioms two_times
end Erdos556External.C13CliqueEdgeLedger
