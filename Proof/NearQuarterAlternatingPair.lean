module
import all NearQuarterLowPair

namespace Erdos556External.NearQuarterAlternatingPair

open Finset NearQuarterLowPair
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {p : Nat} [NeZero p]

omit [NeZero p] in
private theorem small_ne (large : 7 ≤ p) {k : Nat} (pos : 0 < k) (small : k ≤ 6) :
    (k : ZMod p) ≠ 0 := by
  intro eq
  have value := congrArg ZMod.val eq
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at value
  omega

theorem completes (large : 7 ≤ p) {A B : Finset (ZMod p)}
    (independent : Disjoint A (shift A 1))
    (density : 2*A.card+2 = p) (mass : A.card+B.card+2 = p)
    (plus : Disjoint (shift A 2) B) (minus : Disjoint (shift A (-2)) B) :
    ∃ r ∉ A, let F := insert r A
      Disjoint F (shift F 1) ∧ 2*F.card = p ∧ Disjoint F B := by
  classical
  let H := (A ∪ shift A 1)ᶜ
  have hole (x : ZMod p) : x ∈ H ↔ x ∉ A ∧ x - 1 ∉ A := by
    simp [H, shifted]
  have htwo : H.card = 2 := by
    change (A ∪ shift A 1)ᶜ.card = 2
    rw [card_compl, ZMod.card, card_union_of_disjoint independent, shift_card]
    omega
  have no_step (k : Nat) (pos : 0 < k) (small : k ≤ 6) (x : ZMod p) : x + (k : ZMod p) ≠ x := by
    intro eq
    exact small_ne large pos small (add_left_cancel (eq.trans (add_zero x).symm))
  obtain ⟨r,s,rs,named⟩ := card_eq_two.mp htwo
  have completion (r : ZMod p) (rH : r ∈ H) (nextH : r+1 ∈ H) :
      ∃ r ∉ A, let F := insert r A
        Disjoint F (shift F 1) ∧ 2*F.card = p ∧ Disjoint F B := by
    let F := insert r A
    have noR := (hole r).mp rH
    have noNext := (hole (r+1)).mp nextH
    have step : Disjoint F (shift F 1) := by
      apply disjoint_left.mpr
      intro x hx shiftedX
      have previous := shifted.mp shiftedX
      rcases mem_insert.mp hx with rfl | xA
      · rcases mem_insert.mp previous with eq | off
        · have contradiction : x+1 = x := by simpa using (congrArg (fun z : ZMod p => z + 1) eq).symm
          exact (show x+1 ≠ x by simpa only [Nat.cast_one] using no_step 1 (by decide) (by decide) x) contradiction
        · exact noR.2 off
      · rcases mem_insert.mp previous with previousR | previousA
        · have eq : x = r+1 := by simpa using congrArg (fun z : ZMod p => z+1) previousR
          exact noNext.1 (eq ▸ xA)
        · exact disjoint_left.mp independent xA (shifted.mpr previousA)
    have many : 2*F.card = p := by
      change 2*(insert r A).card = p
      rw [card_insert_of_notMem noR.1]
      omega
    have cover : F ∪ shift F 1 = univ := by
      apply eq_univ_of_card
      rw [ZMod.card, card_union_of_disjoint step, shift_card]
      omega
    have neighbour (x : ZMod p) : x ∈ F ↔ x-1 ∉ F := by
      constructor
      · intro yes prev
        exact disjoint_left.mp step yes (shifted.mpr prev)
      · intro prev
        have membership : x ∈ F ∪ shift F 1 := by rw [cover]; simp
        exact (mem_union.mp membership).resolve_right (fun yes => prev (shifted.mp yes))
    have period (x : ZMod p) : x ∈ F ↔ x-2 ∈ F := by
      have first := neighbour x
      have second := neighbour (x-1)
      rw [show x-1-1=x-2 by ring] at second
      tauto
    have included : F ⊆ shift A 2 ∪ shift A (-2) := by
      intro x hx
      have left := (period x).mp hx
      have right : x+2 ∈ F := (period (x+2)).mpr (by simpa using hx)
      by_cases original : x-2 ∈ A
      · exact mem_union_left _ (shifted.mpr original)
      · have equal : x-2 = r := (mem_insert.mp left).resolve_right original
        have apart : x+2 ≠ r := by
          intro wrong
          have same := wrong.trans equal.symm
          have impossible : (4 : ZMod p) = 0 := by
            calc
              4 = (x+2)-(x-2) := by ring
              _ = 0 := sub_eq_zero.mpr same
          exact small_ne large (by decide : 0 < 4) (by decide : 4 ≤ 6) impossible
        have found : x+2 ∈ A := (mem_insert.mp right).resolve_left apart
        apply mem_union_right
        apply shifted.mpr
        simpa [sub_neg_eq_add] using found
    exact ⟨r, noR.1, step, many, (disjoint_union_left.mpr ⟨plus,minus⟩).mono_left included⟩
  by_cases next : s=r+1
  · have rH : r ∈ H := by simp [named]
    exact completion r rH (by rw [←next,named]; simp)
  by_cases prev : r=s+1
  · have sH : s ∈ H := by simp [named]
    exact completion s sH (by rw [←prev,named]; simp)
  have bracket (x : ZMod p) (hx : x ∈ H) : x-2 ∈ A ∧ x+1 ∈ A := by
    have off := (hole x).mp hx
    rcases (show x=r ∨ x=s by simpa [named] using hx) with rfl | rfl
    · constructor
      · by_contra! absent
        have prior : x-1 ∈ H := (hole _).mpr
          ⟨off.2,by simpa only [show x-1-1=x-2 by ring] using absent⟩
        have eq : x-1=s := (show x-1=x ∨ x-1=s by simpa [named] using prior).resolve_left
          (fun eq => no_step 1 (by decide) (by decide) x (by simpa using (congrArg (fun z : ZMod p => z + 1) eq).symm))
        exact prev (by simpa using congrArg (fun z : ZMod p => z+1) eq)
      · by_contra! absent
        have after : x+1 ∈ H := (hole _).mpr ⟨absent,by simpa using off.1⟩
        have eq : x+1=s := (show x+1=x ∨ x+1=s by simpa [named] using after).resolve_left
          (show x+1 ≠ x by simpa only [Nat.cast_one] using no_step 1 (by decide) (by decide) x)
        exact next eq.symm
    · constructor
      · by_contra! absent
        have prior : x-1 ∈ H := (hole _).mpr
          ⟨off.2,by simpa only [show x-1-1=x-2 by ring] using absent⟩
        have eq : x-1=r := (show x-1=r ∨ x-1=x by simpa [named] using prior).resolve_right
          (fun eq => no_step 1 (by decide) (by decide) x (by simpa using (congrArg (fun z : ZMod p => z + 1) eq).symm))
        exact next (by simpa using congrArg (fun z : ZMod p => z+1) eq)
      · by_contra! absent
        have after : x+1 ∈ H := (hole _).mpr ⟨absent,by simpa using off.1⟩
        have eq : x+1=r := (show x+1=r ∨ x+1=x by simpa [named] using after).resolve_right
          (show x+1 ≠ x by simpa only [Nat.cast_one] using no_step 1 (by decide) (by decide) x)
        exact prev eq.symm
  have rH : r ∈ H := by simp [named]
  have sH : s ∈ H := by simp [named]
  have expanded (x : ZMod p) (hx : x ∈ H) : x+2 ∈ shift A 4 \ A := by
    obtain ⟨before,after⟩ := bracket x hx
    exact mem_sdiff.mpr ⟨shifted.mpr (by rw [show x+2-4=x-2 by ring]; exact before),
      fun no => disjoint_left.mp independent no (shifted.mpr (by rw [show x+2-1=x+1 by ring]; exact after))⟩
  have thirdHole (x : ZMod p) (hx : x ∈ H) (missing : x-4 ∉ A) : x-3 ∈ H := by
    have adjacent := (bracket x hx).1
    have preceding : x-3 ∉ A := fun present =>
      disjoint_left.mp independent adjacent (shifted.mpr (by rw [show x-2-1=x-3 by ring]; exact present))
    exact (hole _).mpr ⟨preceding, by rw [show x-3-1=x-4 by ring]; exact missing⟩
  have third : r-4 ∈ A ∨ s-4 ∈ A := by
    by_contra! missing
    obtain ⟨rMissing,sMissing⟩ := missing
    have rBefore : r-3 ∈ H := thirdHole r rH rMissing
    have sBefore : s-3 ∈ H := thirdHole s sH sMissing
    have rToS : r-3=s := (show r-3=r ∨ r-3=s by simpa [named] using rBefore).resolve_left
      (fun eq => no_step 3 (by decide) (by decide) r (by simpa using (congrArg (fun z : ZMod p => z + 3) eq).symm))
    have sToR : s-3=r := (show s-3=r ∨ s-3=s by simpa [named] using sBefore).resolve_right
      (fun eq => no_step 3 (by decide) (by decide) s (by simpa using (congrArg (fun z : ZMod p => z + 3) eq).symm))
    have twice : r-3-3=r := by rw [rToS,sToR]
    have impossible : (6 : ZMod p) = 0 := by
      calc
        6 = r - (r-3-3) := by ring
        _ = 0 := sub_eq_zero.mpr twice.symm
    exact small_ne large (by decide : 0 < 6) (by decide : 6 ≤ 6) impossible
  have third_point (x y : ZMod p) (xH : x ∈ H) (yH : y ∈ H) (xy : x ≠ y)
      (before : x-4 ∈ A) : 3 ≤ (shift A 4 \ A).card := by
    have fst : x ∈ shift A 4 \ A := mem_sdiff.mpr ⟨shifted.mpr before,(hole x).mp xH |>.1⟩
    have snd := expanded x xH
    have trd := expanded y yH
    have xNe : x ≠ x+2 := (no_step 2 (by decide) (by decide) x).symm
    have xNeY : x ≠ y+2 := by
      intro equal
      exact (hole y).mp yH |>.1 (by simpa [equal] using (bracket x xH).1)
    have pair : x+2 ≠ y+2 := fun eq => xy (add_right_cancel eq)
    have sub : ({x,x+2,y+2} : Finset (ZMod p)) ⊆ shift A 4 \ A := by simp [insert_subset_iff, fst,snd,trd]
    have large := card_le_card sub
    simpa [xNe,xNeY,pair] using large
  have expand : 3 ≤ (shift A 4 \ A).card := by
    rcases third with yes | yes
    · exact third_point r s rH sH rs yes
    · exact third_point s r sH rH rs.symm yes
  have delta := card_sdiff_add_card_eq_card (show A ⊆ shift A 4 ∪ A from subset_union_right)
  have deltaSame : (shift A 4 ∪ A) \ A = shift A 4 \ A := by
    ext x
    simp only [mem_sdiff, mem_union]
    tauto
  rw [deltaSame] at delta
  have cost : A.card+3 ≤ (shift A 4 ∪ A).card := by omega
  have shiftedUnion : shift (shift A 2 ∪ shift A (-2)) 2 = shift A 4 ∪ A := by
    ext x
    simp only [shifted, mem_union]
    rw [show x-2-2=x-4 by ring, show x-2-(-2)=x by ring]
  rw [← shiftedUnion,shift_card] at cost
  have allCards := card_bound ((shift A 2 ∪ shift A (-2)) ∪ B)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨plus,minus⟩)] at allCards
  omega

#print axioms completes
end Erdos556External.NearQuarterAlternatingPair
