module
import all C13SixFourExcess
import all C13SixChordRowLimits

/-! Christian Hissibini, private. Count slot losses on physical vertex
sets. The four possible excess slots are paid only once. -/
namespace Erdos556External.C13SixReturnCredit

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixOffRows C13CliqueSixLongBudget C13SixChordRowLimits
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

noncomputable def credit (M : Shortest G f 6) (S : Finset (Fin n)) : Nat :=
  ∑ z∈S, (3-(slots M z).card)

theorem mono (M : Shortest G f 6) {A B : Finset (Fin n)} (sub : A⊆B) :
    credit M A≤credit M B := by
  unfold credit
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)

theorem at_least (M : Shortest G f 6) {A B : Finset (Fin n)} (sub : A⊆B) {bound : Nat}
    (few : ∀ z∈A,(slots M z).card≤bound) : (3-bound)*A.card≤credit M B := by
  refine le_trans ?_ (mono M sub)
  have each (x : Fin n) (h : x∈A) : 3-bound≤3-(slots M x).card := Nat.sub_le_sub_left (few x h) _
  have s := Finset.sum_le_sum (s:=A) each
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at s
  exact s

theorem paid (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex) :
    (∑ x∈W,(slots M x).card)+credit M W≤3*W.card+4 := by
  classical
  let X := W.filter (fun z=>(slots M z).card≤3)
  let Y := W\X
  have dis : Disjoint X Y := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have cover : X∪Y=W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have count := Finset.card_union_of_disjoint dis
  rw [cover] at count
  have sum : (∑ z∈W,(slots M z).card)=(∑ z∈X,(slots M z).card)+(∑ z∈Y,(slots M z).card) := by
    rw [←Finset.sum_union dis,cover]
  have gain : credit M W=credit M X := by
    unfold credit
    symm
    apply Finset.sum_filter_of_ne
    intro z _ pos
    omega
  have exact : (∑ z∈X,(slots M z).card)+credit M X=3*X.card := by
    unfold credit
    rw [←Finset.sum_add_distrib,Finset.sum_congr rfl (g:=fun _=>3) (fun z hz=>by
      have := (Finset.mem_filter.mp hz).2
      omega),Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have rest := C13SixFourExcess.paid M long Y (fun z hz=>out z (Finset.mem_sdiff.mp hz).1)
    (fun z hz=>off z (Finset.mem_sdiff.mp hz).1)
  omega

theorem rowBound (M : Shortest G f 6) (long : 11≤M.length) (brief : M.length≤12)
    {W : Finset (Fin n)} (out : ∀ x∈W,x∉Set.range f) (off : ∀ x∈W,x∉Set.range M.route.path.vertex)
    (t : Fin 6) (chord : t=0 ∨ ∃ a c : Fin 5,a.val+c.val+1=t.val ∧ C13CliqueSixChordBudget.touch M long a c)
    {x y : Fin n} (k : Fin 5) (mark : y∈marked G f W)
    (P : On (relation G) k.val x y (↑W : Set (Fin n))) : (slots M x).card≤contactCap t.val k.val := by
  obtain ⟨bare,actual⟩ := C13SixChordRowLimits.paid M long brief out off k mark P
  rcases chord with rfl|⟨a,c,eq,edge⟩
  · exact bare
  have fit : a.val+c.val≤4 := by have := t.isLt;omega
  exact eq ▸ actual a c fit edge

#print axioms paid
#print axioms rowBound
end Erdos556External.C13SixReturnCredit

