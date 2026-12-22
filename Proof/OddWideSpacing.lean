module
import all Erdos556External.ExactLongDetours
import all Erdos556External.EvenAdaptiveDepartures

namespace Erdos556External.OddWideSpacing
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def Near {n : Nat} (width : Nat) (a b : Fin n) : Prop :=
  a.val+8≤b.val ∧ b.val≤a.val+width

private def members {n k : Nat} (A : Finset (Fin n)) (embed : Fin k→Fin n) : Finset (Fin k) :=
  Finset.univ.filter (fun i=>embed i∈A)

private theorem block_bound {n k width : Nat} {A : Finset (Fin n)} {embed : Fin k→Fin n}
    (turn : Fin k → Fin k) (injective : Function.Injective turn)
    (ab : ∀ i,Near width (embed i) (embed (turn i)) ∨ Near width (embed (turn i)) (embed i))
    (separated : ∀ a∈A,∀ b∈A,¬Near width a b) : (members A embed).card≤k/2 := by
  let B := members A embed
  have complement : B.image turn ⊆ Bᶜ := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_compl.mpr
    intro second
    have firstAt := (Finset.mem_filter.mp hi).2
    have secondAt := (Finset.mem_filter.mp second).2
    rcases ab i with forward | backward
    · exact separated _ firstAt _ secondAt forward
    exact separated _ secondAt _ firstAt backward
  have count := Finset.card_le_card complement
  rw [Finset.card_image_of_injective B injective,Finset.card_compl,Fintype.card_fin] at count
  change (members A embed).card≤k-(members A embed).card at count
  omega

private theorem cover_bound {n c k width : Nat} {A : Finset (Fin n)}
    (label : Fin c × Fin k→Fin n) (onto : Function.Surjective label)
    (turn : Fin k→Fin k) (inj : Function.Injective turn)
    (ab : ∀ i j,Near width (label (i,j)) (label (i,turn j)) ∨
      Near width (label (i,turn j)) (label (i,j)))
    (separated : ∀ a∈A,∀ b∈A,¬Near width a b) : A.card≤c*(k/2) := by
  let B (i : Fin c) := members A (fun j=>label (i,j))
  let index (a : ↥A) : Fin c × Fin k := Classical.choose (onto a.val)
  have indexCorrect (a : ↥A) : label (index a)=a.val := Classical.choose_spec (onto a.val)
  let send (a : ↥A) : Σ i : Fin c, ↥(B i) :=
    ⟨(index a).1,⟨(index a).2,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by change label (index a)∈A; rw [indexCorrect a]; exact a.property⟩⟩⟩
  let recover (p : Σ i : Fin c, ↥(B i)) : Fin n := label (p.1,p.2.val)
  have injective : Function.Injective send := by
    intro a b same
    exact Subtype.ext ((indexCorrect a).symm.trans ((congrArg recover same).trans (indexCorrect b)))
  have count := Fintype.card_le_of_injective send injective
  rw [Fintype.card_sigma] at count
  simp only [Fintype.card_coe] at count
  have upper : ∑ i : Fin c,(B i).card≤∑ _i : Fin c,k/2 :=
    Finset.sum_le_sum (fun i _=>block_bound turn inj (ab i) separated)
  have total : (∑ _i : Fin c,k/2)=c*(k/2) := by simp
  exact count.trans (upper.trans_eq total)

private def label51 (pair : Fin 3 × Fin 17) : Fin 51 :=
  ⟨17*pair.1.val+(8*pair.2.val)%17,by omega⟩

private def label54 (pair : Fin 6 × Fin 9) : Fin 54 :=
  ⟨18*(pair.1.val/2)+2*((4*pair.2.val)%9)+pair.1.val%2,by omega⟩

private def cycles56 : List (List Nat) :=
  [[0,8,16,5,13,2,10],[1,9,17,6,14,3,11],[4,12,21,29,18,7,15],
   [38,46,54,44,52,41,49],[39,47,55,45,53,42,50],[26,34,43,51,40,48,37],
   [20,28,36,25,33,23,31],[19,27,35,24,32,22,30]]

private def label56 (pair : Fin 8 × Fin 7) : Fin 56 :=
  let v := ((cycles56[pair.1.val]?.getD [])[pair.2.val]?).getD 0
  ⟨v%56,by omega⟩

private def label60 (pair : Fin 12 × Fin 5) : Fin 60 :=
  ⟨4*(5*(pair.1.val/4)+(2*pair.2.val)%5)+pair.1.val%4,by omega⟩

private theorem cap51 {A : Finset (Fin 51)} (apart : ∀ a∈A,∀ b∈A,¬Near 9 a b) : A.card≤24 :=
  cover_bound label51 (by unfold Function.Surjective;decide +kernel) (fun j=>j+1)
    (by decide +kernel) (by unfold Near;decide +kernel) apart

private theorem cap54 {A : Finset (Fin 54)} (apart : ∀ a∈A,∀ b∈A,¬Near 10 a b) : A.card≤24 :=
  cover_bound label54 (by unfold Function.Surjective;decide +kernel) (fun j=>j+1)
    (by decide +kernel) (by unfold Near;decide +kernel) apart

private theorem cap56 {A : Finset (Fin 56)} (apart : ∀ a∈A,∀ b∈A,¬Near 11 a b) : A.card≤24 :=
  cover_bound label56 (by unfold Function.Surjective;decide +kernel) (fun j=>j+1)
    (by decide +kernel) (by unfold Near;decide +kernel) apart

private theorem cap60 {A : Finset (Fin 60)} (apart : ∀ a∈A,∀ b∈A,¬Near 12 a b) : A.card≤24 :=
  cover_bound label60 (by unfold Function.Surjective;decide +kernel) (fun j=>j+1)
    (by decide +kernel) (by unfold Near;decide +kernel) apart

private theorem select {p n width : Nat} (bound : p<n)
    (cap : ∀ {A : Finset (Fin n)},(∀ a∈A,∀ b∈A,¬Near width a b) → A.card≤24)
    (f : Fin 25→Fin (p+1)) (once : Function.Injective f) :
    ∃ i j,(f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+width := by
  let position (i : Fin 25) : Fin n := ⟨(f i).val,by have lt:=(f i).isLt;omega⟩
  have positionInjective : Function.Injective position := by
    intro i j same
    exact once (Fin.ext (congrArg (fun k : Fin n=>k.val) same))
  let A := Finset.univ.image position
  have size : A.card=25 := by simp [A,Finset.card_image_of_injective _ positionInjective]
  by_contra absent
  have sharp : ∀ a∈A,∀ b∈A,¬Near width a b := by
    intro a inA b inB near
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inA
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp inB
    exact absent ⟨i,j,near.1,near.2⟩
  exact (by decide : ¬25≤24) (size ▸ cap sharp)

theorem select9 {p : Nat} (bound : p≤50) (f : Fin 25→Fin (p+1)) (once : Function.Injective f) :
    ∃ i j,(f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+9 :=
  select (by omega : p<51) cap51 f once

theorem select10 {p : Nat} (bound : p≤53) (f : Fin 25→Fin (p+1)) (once : Function.Injective f) :
    ∃ i j,(f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+10 :=
  select (by omega : p<54) cap54 f once

theorem select11 {p : Nat} (bound : p≤55) (f : Fin 25→Fin (p+1)) (once : Function.Injective f) :
    ∃ i j,(f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+11 :=
  select (by omega : p<56) cap56 f once

theorem select12 {p : Nat} (bound : p≤59) (f : Fin 25→Fin (p+1)) (once : Function.Injective f) :
    ∃ i j,(f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+12 :=
  select (by omega : p<60) cap60 f once

#print axioms select11
#print axioms select12
end Erdos556External.OddWideSpacing
