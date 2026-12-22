module
import all Erdos556External.Even47DetourCertificate
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.Even47Bicycle
import all Erdos556External.Even47ShortDetours
import all Erdos556External.Even47LongDetours
import all Erdos556External.ShortOutsideEightFinite21

/-! Christian Hissibini, private. The recurrence and numerical detour
margins are the only remaining arguments. The source revision with the
21-edge margin is required for the initial shortening below. -/
namespace Erdos556External.Even47Ramsey

open SimpleGraph Erdos556 Erdos556.OddWindows
open Even47Numerics PathExtension TwoPathExtension
set_option autoImplicit false

theorem close_detour {k : Nat} (certified : Even47DetourMargins.verify k=true) :
    Even47Bicycle.CloseDetour k := by
  classical
  intro V _ p q δ G minimum delta margin pLong pCap qLong P Q apart i j separated near enter leave
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤Even47DeparturePairs.upper p := by dsimp only [target];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    ShortOutsideEightFinite21.shorten_eight G minimum margin P Q qLong apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have size : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases small : length≤6
      · exact Even47ShortDetours.extend G minimum margin P R newApart pLong long small
      have longDetour : 7≤length := by omega
      have lengthBudget : length+2≤Even47DeparturePairs.upper p := by omega
      have wide : 48≤p := by
        by_contra shortStandard
        simp only [Even47DeparturePairs.upper,Even47DetourMargins.upper,
          if_pos (by omega : p≤47)] at lengthBudget
        omega
      have choices := Even47DetourMargins.choose_count certified wide pCap longDetour lengthBudget
      exact Even47LongDetours.extend G minimum delta margin P R newApart longDetour choices
    rcases extension with ready | outside
    · exact noStandard ready
    obtain ⟨d,one,two,U,uStart,uEnd,uApart⟩ := outside
    have eligibleLonger : eligible (length+d) :=
      ⟨by omega,U,uStart.trans start,uEnd.trans finish,uApart⟩
    have contradict : length+d≤length := Nat.le_findGreatest (by omega) eligibleLonger
    omega
  apply noStandard
  apply bridge_detour P R newApart i j (by omega) (by dsimp only [target] at size;omega)
    (by dsimp only [target] at nearEnough;omega)
  · rw [start]
    exact enter
  · rw [finish]
    exact leave

theorem ramsey_half {k : Nat} (large : 47≤k)
    (terminal : 3*Even47Recurrence.cap k (order k)<pairs (order k))
    (margins : Even47DetourMargins.verify k=true) :
    RamseyProperty (2*k) (4*(2*k)-3) :=
  Even47Bicycle.ramsey_half large terminal (close_detour margins)

theorem annexA_extension (n : Nat) (lower : 94≤n) (even : n%2=0)
    (terminal : 3*Even47Recurrence.cap (n/2) (order (n/2))<pairs (order (n/2)))
    (margins : Even47DetourMargins.verify (n/2)=true) : AnnexA n (4*n-3) := by
  have exactLength : 2*(n/2)=n := by omega
  have half := ramsey_half (by omega : 47≤n/2) terminal margins
  rw [exactLength] at half
  exact (annexA_iff_ramseyProperty (by omega)).mpr half

theorem ramsey_moderate {k : Nat} (large : 47≤k) (upper : k≤115)
    (profile : Profile k) : RamseyProperty (2*k) (4*(2*k)-3) :=
  Even47Bicycle.ramsey_from_profile large profile
    (close_detour (Even47DetourCertificate.all_checked large upper))

theorem annexA_from_profile (n : Nat) (lower : 94≤n) (upper : n≤230) (even : n%2=0)
    (candidate : Nonempty (Profile (n/2))) : AnnexA n (4*n-3) := by
  obtain ⟨profile⟩ := candidate
  have exactLength : 2*(n/2)=n := by omega
  have half := ramsey_moderate (by omega : 47≤n/2) (by omega : n/2≤115) profile
  rw [exactLength] at half
  exact (annexA_iff_ramseyProperty (by omega)).mpr half

theorem annexA_from_rows (n : Nat) (lower : 94≤n) (upper : n≤230) (even : n%2=0)
    (values : Nat → Nat)
    (rows : (List.range (order (n/2)+1)).all (Even47ProfileWitness.row (n/2) values)=true)
    (last : 3*values (order (n/2))<pairs (order (n/2))) :
    AnnexA n (4*n-3) :=
  annexA_from_profile n lower upper even (Even47ProfileWitness.profile_from_rows (n/2) values rows last)

#print axioms ramsey_moderate
#print axioms annexA_from_profile
#print axioms annexA_from_rows
#print axioms close_detour
#print axioms ramsey_half
#print axioms annexA_extension

end Erdos556External.Even47Ramsey
