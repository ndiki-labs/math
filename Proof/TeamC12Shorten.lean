module
import all TeamC12Framework
import all C12ShortenEight
import all C12Eight
import all C12Eight7
import all C12Seven
import all C12Six

namespace Erdos556External.TeamC12CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem budget (s : Fin 46) (lower : 24≤s.val) :
    let d := C12ProfileTables.degree s.val
    s.val+4≤4*d ∧ 8≤d-1 ∧ 6≤C12ProfileTables.links s.val-1 ∧
      s.val-1≤3*(d-1)+9 := by
  revert lower s
  decide +kernel

theorem shorten : TeamC12CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ long roof qLong P Q apart i j gap enter leave standard noGrowth _
  obtain ⟨density,stock,_,short⟩ := budget order lower
  let δ := C12ProfileTables.degree order.val-1
  have ord : Fintype.card V≤3*δ+9 := by rw [size]; exact short
  have margin : Fintype.card V+1≤4*δ := by dsimp [δ]; omega
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ :=
    C12ShortenEight.shorten_with_reserve G minimum margin (by omega) long roof P Q qLong apart standard noGrowth
  let within (target : Nat) := ∃ r : Nat,3≤r ∧ r≤target ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
      ∀ a b,P.vertex a≠R.vertex b
  have eight : within 8 := ⟨r,lo,hi,R,first,last,fresh⟩
  clear first last fresh lo hi R r
  have seven : within 7 := by
    obtain ⟨r,lo,hi,R,first,last,fresh⟩ := eight
    by_cases small : r≤7
    · exact ⟨r,lo,small,R,first,last,fresh⟩
    have eq : r=8 := by omega
    subst r
    have h1 : G.Adj (P.vertex i) (R.vertex 0) := by rw [first];exact enter
    have h2 : G.Adj (R.vertex (Fin.last 8)) (P.vertex j) := by rw [last];exact leave
    by_cases low : p≤6
    · exact (noGrowth (C16Splice.insert G P R fresh i j (by omega) (by omega) (by omega) h1 h2)).elim
    by_cases border : p=7
    · subst p
      obtain ⟨u,l,h,S,a,b,c⟩ := C12Eight7.shorten G minimum P R fresh noGrowth i j gap h1 h2 ord margin
      exact ⟨u,l,h,S,a.trans first,b.trans last,c⟩
    obtain ⟨u,l,h,S,a,b,c⟩ := C12Eight.shorten G minimum P R fresh noGrowth i j gap h1 h2 (by omega) roof ord margin
    exact ⟨u,l,h,S,a.trans first,b.trans last,c⟩
  have six : within 6 := by
    obtain ⟨r,lo,hi,R,first,last,fresh⟩ := seven
    by_cases small : r≤6
    · exact ⟨r,lo,small,R,first,last,fresh⟩
    have eq : r=7 := by omega
    subst r
    have h1 : G.Adj (P.vertex i) (R.vertex 0) := by rw [first];exact enter
    have h2 : G.Adj (R.vertex (Fin.last 7)) (P.vertex j) := by rw [last];exact leave
    by_cases low : p≤7
    · exact (noGrowth (C16Splice.insert G P R fresh i j (by omega) (by omega) (by omega) h1 h2)).elim
    obtain ⟨u,l,h,S,a,b,c⟩ := C12Seven.shorten G minimum P R fresh noGrowth i j gap h1 h2 (by omega) roof ord margin stock
    exact ⟨u,l,h,S,a.trans first,b.trans last,c⟩
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ := six
  by_cases small : r≤5
  · exact ⟨r,lo,by omega,R,first,last,fresh⟩
  have eq : r=6 := by omega
  subst r
  have h1 : G.Adj (P.vertex i) (R.vertex 0) := by rw [first];exact enter
  have h2 : G.Adj (R.vertex (Fin.last 6)) (P.vertex j) := by rw [last];exact leave
  by_cases low : p≤8
  · exact (noGrowth (C16Splice.insert G P R fresh i j (by omega) (by omega) (by omega) h1 h2)).elim
  have full : p=9 := by omega
  subst p
  obtain ⟨u,l,h,S,a,b,c⟩ := C12Six.shorten G minimum P R fresh noGrowth i j gap h1 h2 stock ord margin
  exact ⟨u,by omega,by omega,S,a.trans first,b.trans last,c⟩

#print axioms shorten
end Erdos556External.TeamC12CloseDetour
