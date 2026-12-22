module
import all Erdos556External.ComplementaryPathCover
import all Erdos556.CyclicOpening

/-! Private #556, Christian Hissibini.
Actual longest paths and exact truncations for the opposed-reserve
length comparison. Only bounded natural lengths are optimized. No
enumeration of graphs, colourings or permutations is assumed.
-/
namespace Erdos556External.MaximalReservePaths

open Erdos556 Erdos556Splices

theorem bounded_maximum (P : Nat → Prop) (zero : P 0) (bound : Nat)
    (bounded : ∀ n,P n → n ≤ bound) : ∃ n,P n ∧ ∀ k,P k → k ≤ n := by
  classical
  induction bound with
  | zero => exact ⟨0,zero,bounded⟩
  | succ bound ih =>
    by_cases atTop : P (bound+1)
    · exact ⟨bound+1,atTop,bounded⟩
    · apply ih
      intro n hn
      have le := bounded n hn
      have ne : n ≠ bound+1 := fun eq => atTop (eq ▸ hn)
      omega

theorem longest_simple_path {V : Type u} (vertices : List V) (edge : V → V → Prop) :
    ∃ P : List V,Simple edge P ∧ P ⊆ vertices ∧
      ∀ Q : List V,Simple edge Q → Q ⊆ vertices → Q.length ≤ P.length := by
  let attainable := fun n => ∃ P : List V,Simple edge P ∧ P ⊆ vertices ∧ P.length=n
  have zero : attainable 0 := ⟨[],⟨by simp,.nil⟩,by simp,rfl⟩
  have bounded : ∀ n,attainable n → n ≤ vertices.length := by
    intro n hn
    obtain ⟨P,simple,subset,size⟩ := hn
    have le := simple.1.length_le_of_subset subset
    omega
  obtain ⟨n,⟨P,simple,subset,size⟩,maximum⟩ := bounded_maximum attainable zero vertices.length bounded
  refine ⟨P,simple,subset,?_⟩
  intro Q qSimple qSubset
  have le := maximum Q.length ⟨Q,qSimple,qSubset,rfl⟩
  omega

theorem exact_truncation {V : Type u} (edge : V → V → Prop) (P : List V)
    (simple : Simple edge P) (length : Nat) (within : length ≤ P.length-1) :
    ∃ Q : List V,Simple edge Q ∧ Q.Sublist P ∧ Q.length-1=length ∧
      (0 < length → Q.length=length+1) := by
  by_cases emptyLength : length=0
  · exact ⟨[],⟨by simp,.nil⟩,List.nil_sublist _,by simp [emptyLength],by omega⟩
  · have size : (P.take (length+1)).length=length+1 := by
      rw [List.length_take,Nat.min_eq_left (by omega)]
    refine ⟨P.take (length+1),⟨simple.1.take,CyclicOpening.chain_take simple.2 _⟩,
      List.take_sublist _ _,by rw [size]; omega,fun _ => size⟩

theorem maximal_two_colour_paths {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (palette : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → colour x y=red ∨ colour x y=green) :
    ∃ R G : List (Fin N),Simple (fun x y => colour x y=red) R ∧ R ⊆ vertices ∧
      Simple (fun x y => colour x y=green) G ∧ G ⊆ vertices ∧
      vertices.length ≤ (R.length-1)+(G.length-1)+2 ∧
      (∀ P : List (Fin N),Simple (fun x y => colour x y=red) P → P ⊆ vertices → P.length ≤ R.length) ∧
      (∀ P : List (Fin N),Simple (fun x y => colour x y=green) P → P ⊆ vertices → P.length ≤ G.length) := by
  obtain ⟨R,redSimple,redSubset,redMaximum⟩ := longest_simple_path vertices (fun x y => colour x y=red)
  obtain ⟨G,greenSimple,greenSubset,greenMaximum⟩ := longest_simple_path vertices (fun x y => colour x y=green)
  obtain ⟨P,Q,perm,pSimple,qSimple,apart,budget⟩ :=
    ComplementaryPathCover.simple_partition vertices distinct colour symmetric red green palette
  have pSubset : P ⊆ vertices := fun _ hx => perm.mem_iff.mp (List.mem_append_left _ hx)
  have qSubset : Q ⊆ vertices := fun _ hx => perm.mem_iff.mp (List.mem_append_right _ hx)
  have redBound := redMaximum P pSimple pSubset
  have greenBound := greenMaximum Q qSimple qSubset
  refine ⟨R,G,redSimple,redSubset,greenSimple,greenSubset,?_,redMaximum,greenMaximum⟩
  omega

#check bounded_maximum
#print axioms bounded_maximum
#check longest_simple_path
#print axioms longest_simple_path
#check exact_truncation
#print axioms exact_truncation
#check maximal_two_colour_paths
#print axioms maximal_two_colour_paths

end Erdos556External.MaximalReservePaths
