module
import all C13CliqueSevenNearLedger
import all C13CliqueSevenQuadrupleLedger
import all C13CliqueSevenLongNumbers

/-! Christian Hissibini, private. Pay for the actual off-path contacts
using the specific short paths which eliminate mixed and quadruple rows. -/
namespace Erdos556External.C13CliqueSevenLongContacts

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSevenOffRows
open C13CliqueSevenBandPaths C13CliqueSevenPairCertificates C13CliqueSevenTripleTypes
open C13CliqueSevenNearGeometry C13CliqueSevenNearLedger
open C13CliqueSevenPathContacts (ends)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

private noncomputable def group (M : Shortest G f 5) (U : Finset (Fin n)) (a b : Pattern) :=
  U.filter (fun x=>Matches M x a ∨ Matches M x b)

private theorem ban (M : Shortest G f 5) (long : 11≤M.length)
    {U : Finset (Fin n)} {x : Fin n} (xOut : x∉Set.range f) (xOff : x∉Set.range M.route.path.vertex)
    (out : ∀ z∈U,z∉Set.range f) (off : ∀ z∈U,z∉Set.range M.route.path.vertex) (absent : x∉U)
    {p a b : Pattern} (hit : Matches M x p) (one : Certificate p a) (two : Certificate p b) :
    (group M U a b).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨mem,atY⟩ := Finset.mem_filter.mp hy
  apply absent
  rcases atY with first|second
  · exact (incompatible one M long xOut (out y mem) xOff (off y mem) hit first).symm ▸ mem
  exact (incompatible two M long xOut (out y mem) xOff (off y mem) hit second).symm ▸ mem

private theorem left_near {M : Shortest G f 5} {W : Finset (Fin n)} {x : Fin n}
    (h : x∈C13CliqueSevenQuadrupleLedger.left M W) : NearLeft M x := by
  left
  rw [(Finset.mem_filter.mp h).2]
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
  rcases hi with rfl|rfl|rfl <;> simp

private theorem right_near {M : Shortest G f 5} {W : Finset (Fin n)} {x : Fin n}
    (h : x∈C13CliqueSevenQuadrupleLedger.right M W) : NearRight M x := by
  right
  rw [(Finset.mem_filter.mp h).2]
  intro i hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi ⊢
  rcases hi with eq|eq|eq <;> rw [eq] <;> simp

theorem paid (M : Shortest G f 5) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ z∈W,z∉Set.range f) (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    (∑ x∈W,((slots M x).card + (if 0<(attachments G f x).card then 1 else 0))) ≤
      3*W.card+C13CliqueSevenLongNumbers.bonus (ends M) (nearSet M W).card := by
  classical
  let Z := nearSet M W
  let U := (W.filter (fun x=>0<(attachments G f x).card))\Z
  let L₁ := group M U .left018 .left019
  let L₂ := group M U .left029 .left129
  let R₁ := group M U .right189 .right089
  let R₂ := group M U .right079 .right078
  let Q := C13CliqueSevenQuadrupleLedger.all M W
  let T := W.filter (fun x=>0<(attachments G f x).card ∧ 3≤(slots M x).card)
  have inU (x : Fin n) (hx : x∈U) : x∈W ∧ 0<(attachments G f x).card ∧ x∉Z := by
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hx
    exact ⟨(Finset.mem_filter.mp yes).1,(Finset.mem_filter.mp yes).2,no⟩
  have outU (x : Fin n) (hx : x∈U) := out x (inU x hx).1
  have offU (x : Fin n) (hx : x∈U) := off x (inU x hx).1
  have liveU (x : Fin n) (hx : x∈U) := (inU x hx).2.1
  have caps : L₁.card≤2 ∧ L₂.card≤2 ∧ R₁.card≤2 ∧ R₂.card≤2 :=
    C13CliqueSevenMixedCaps.bounds M long U outU offU liveU
  have tally : T.card≤Z.card+L₁.card+L₂.card+R₁.card+R₂.card := by
    have subset : T⊆((((Z∪L₁)∪L₂)∪R₁)∪R₂) := by
      intro x hx
      obtain ⟨xW,live,three⟩ := Finset.mem_filter.mp hx
      by_cases near : x∈Z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ near)))
      have xU : x∈U := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨xW,live⟩,near⟩
      rcases classify M long (out x xW) (off x xW) live three with onL|onR|mixedL|mixedR
      · exact (near (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xW,live,onL⟩))).elim
      · exact (near (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xW,live,onR⟩))).elim
      · rcases mixedL with h|h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xU,h⟩))))
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xU,h⟩)))
      rcases mixedR with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xU,h⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xU,h⟩)
    have bound := Finset.card_le_card subset
    have one := Finset.card_union_le Z L₁
    have two := Finset.card_union_le (Z∪L₁) L₂
    have three := Finset.card_union_le ((Z∪L₁)∪L₂) R₁
    have four := Finset.card_union_le (((Z∪L₁)∪L₂)∪R₁) R₂
    omega
  let markedL := 2≤(attachments G f M.route.x).card
  let markedR := 2≤(attachments G f M.route.y).card
  have noLeftMark (yes : markedR) : L₂.card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨xU,one|two⟩ := Finset.mem_filter.mp hx
    · exact can_left_two M long (outU x xU) (offU x xU) (liveU x xU) yes (one 2 (by decide +kernel))
    exact can_left_two M long (outU x xU) (offU x xU) (liveU x xU) yes (two 2 (by decide +kernel))
  have noRightMark (yes : markedL) : R₂.card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨xU,one|two⟩ := Finset.mem_filter.mp hx
    · exact can_right_two M long (outU x xU) (offU x xU) (liveU x xU) yes (one 7 (by decide +kernel))
    exact can_right_two M long (outU x xU) (offU x xU) (liveU x xU) yes (two 7 (by decide +kernel))
  have away (x : Fin n) (hx : x∈Z) : x∉U := fun yes=>(inU x yes).2.2 hx
  have noLeftNear (yes : (flank M W true).Nonempty) : L₂.card=0 := by
    obtain ⟨x,hx⟩ := yes
    obtain ⟨mem,_,shape⟩ := flank_data M hx
    exact ban M long (out x mem) (off x mem) outU offU (away x (Finset.mem_union_left _ hx))
      (near_left_matches shape) leftNear029 leftNear129
  have noRightNear (yes : (flank M W false).Nonempty) : R₂.card=0 := by
    obtain ⟨x,hx⟩ := yes
    obtain ⟨mem,_,shape⟩ := flank_data M hx
    exact ban M long (out x mem) (off x mem) outU offU (away x (Finset.mem_union_right _ hx))
      (near_right_matches shape) rightNear079 rightNear078
  have noLeftQuad (yes : (C13CliqueSevenQuadrupleLedger.left M W).Nonempty) : L₂.card=0 := by
    obtain ⟨x,hx⟩ := yes
    have mem := Finset.mem_of_mem_filter x hx
    have notIn : x∉U := by
      intro xU
      exact (inU x xU).2.2 (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨mem,liveU x xU,left_near hx⟩))
    exact ban M long (out x mem) (off x mem) outU offU notIn
      (C13CliqueSevenQuadrupleLedger.matches_left hx) leftQuad029 leftQuad129
  have noRightQuad (yes : (C13CliqueSevenQuadrupleLedger.right M W).Nonempty) : R₂.card=0 := by
    obtain ⟨x,hx⟩ := yes
    have mem := Finset.mem_of_mem_filter x hx
    have notIn : x∉U := by
      intro xU
      exact (inU x xU).2.2 (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨mem,liveU x xU,right_near hx⟩))
    exact ban M long (out x mem) (off x mem) outU offU notIn
      (C13CliqueSevenQuadrupleLedger.matches_right hx) rightQuad079 rightQuad078
  have quad := C13CliqueSevenQuadrupleLedger.at_most M long W out off
  change Q.card≤2 ∧ _ ∧ (2≤Q.card→_) at quad
  have leftCrowd (yes : 2≤(flank M W true).card) :
      C13CliqueSevenQuadrupleLedger.left M W=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y,hy,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset (Fin n)).card < (flank M W true).card by simp;omega)
    have diff : y≠x := by simpa using ne
    obtain ⟨yW,_,shape⟩ := flank_data M hy
    have xW := Finset.mem_of_mem_filter x hx
    exact diff (incompatible leftNearQuad M long (out y yW) (out x xW) (off y yW) (off x xW)
      (near_left_matches shape) (C13CliqueSevenQuadrupleLedger.matches_left hx))
  have rightCrowd (yes : 2≤(flank M W false).card) :
      C13CliqueSevenQuadrupleLedger.right M W=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y,hy,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset (Fin n)).card < (flank M W false).card by simp;omega)
    have diff : y≠x := by simpa using ne
    obtain ⟨yW,_,shape⟩ := flank_data M hy
    have xW := Finset.mem_of_mem_filter x hx
    exact diff (incompatible rightNearQuad M long (out y yW) (out x xW) (off y yW) (off x xW)
      (near_right_matches shape) (C13CliqueSevenQuadrupleLedger.matches_right hx))
  have zEq : Z.card=(flank M W true).card+(flank M W false).card :=
    Finset.card_union_of_disjoint (apart M long W out off)
  have noFlankL (h : markedR) : (flank M W true).card=0 := by
    rw [unavailable_left M long W out off h,Finset.card_empty]
  have noFlankR (h : markedL) : (flank M W false).card=0 := by
    rw [unavailable_right M long W out off h,Finset.card_empty]
  have close : T.card+Q.card≤C13CliqueSevenLongNumbers.bonus (ends M) Z.card := by
    unfold C13CliqueSevenLongNumbers.bonus ends
    change _ ≤ Z.card + 8 - 2*((if markedL then 1 else 0)+(if markedR then 1 else 0)) -
      (if 0<Z.card then 2 else 0) + 2 -
      (if (if markedL then 1 else 0)+(if markedR then 1 else 0)=1 ∧ Z.card≠1 then 1 else 0)
    obtain ⟨cL₁,cL₂,cR₁,cR₂⟩ := caps
    obtain ⟨q₂,q₁,both⟩ := quad
    by_cases ml : markedL <;> by_cases mr : markedR
    · rw [if_pos ml,if_pos mr]
      have := noFlankL mr
      have := noFlankR ml
      have := noLeftMark mr
      have := noRightMark ml
      have zZero : Z.card=0 := by omega
      norm_num [zZero]
      omega
    · rw [if_pos ml,if_neg mr]
      have dead := noRightMark ml
      have emptyR := noFlankR ml
      by_cases near : Z.card=0
      · norm_num [near]
        by_cases many : 2≤Q.card
        · have := noLeftQuad (both many).1
          omega
        omega
      have positive : 0<Z.card := by omega
      rw [if_pos positive]
      have deadL := noLeftNear (Finset.card_pos.mp (by omega))
      by_cases one : Z.card=1
      · norm_num [one]
        omega
      have small := q₁ (Or.inl (leftCrowd (by omega)))
      change Q.card≤1 at small
      norm_num [one]
      omega
    · rw [if_neg ml,if_pos mr]
      have dead := noLeftMark mr
      have emptyL := noFlankL mr
      by_cases near : Z.card=0
      · norm_num [near]
        by_cases many : 2≤Q.card
        · have := noRightQuad (both many).2
          omega
        omega
      have positive : 0<Z.card := by omega
      rw [if_pos positive]
      have deadR := noRightNear (Finset.card_pos.mp (by omega))
      by_cases one : Z.card=1
      · norm_num [one]
        omega
      have small := q₁ (Or.inr (rightCrowd (by omega)))
      change Q.card≤1 at small
      norm_num [one]
      omega
    · rw [if_neg ml,if_neg mr]
      by_cases no : Z.card=0
      · norm_num [no]
        omega
      have positive : 0<Z.card := by omega
      rw [if_pos positive]
      norm_num
      by_cases here : 0<(flank M W true).card
      · have := noLeftNear (Finset.card_pos.mp here)
        omega
      have := noRightNear (Finset.card_pos.mp (by omega))
      omega
  have point (x : Fin n) (hx : x∈W) :
      (slots M x).card + (if 0<(attachments G f x).card then 1 else 0) ≤
        3+(if x∈T then 1 else 0)+(if x∈Q then 1 else 0) := by
    have cap := at_most_four M long (out x hx) (off x hx)
    have tEq : x∈T ↔ 0<(attachments G f x).card ∧ 3≤(slots M x).card :=
      Finset.mem_filter.trans ⟨And.right,fun h=>⟨hx,h⟩⟩
    have qEq : x∈Q ↔ (slots M x).card=4 :=
      Finset.mem_filter.trans ⟨And.right,fun h=>⟨hx,h⟩⟩
    rw [ite_congr (propext tEq) (fun _=>rfl) (fun _=>rfl),ite_congr (propext qEq) (fun _=>rfl) (fun _=>rfl)]
    split <;> split <;> split <;> omega
  have pay := Finset.sum_le_sum (s:=W) point
  have pick (S : Finset (Fin n)) (sub : S⊆W) : W.filter (fun x=>x∈S)=S := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right,fun hx=>⟨sub hx,hx⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one] at pay
  rw [pick T (Finset.filter_subset _ _),pick Q (Finset.filter_subset _ _)] at pay
  rw [Nat.mul_comm W.card 3] at pay
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one]
  change _≤3*W.card+C13CliqueSevenLongNumbers.bonus (ends M) Z.card
  omega

#print axioms paid
end Erdos556External.C13CliqueSevenLongContacts
