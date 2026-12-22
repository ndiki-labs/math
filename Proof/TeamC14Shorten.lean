module
import all TeamC14Framework
import all C14ShortenEight
import all C14Seven
import all C14Eight

namespace Erdos556External.TeamC14CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def allowance (s : Nat) : Nat := 4*C14ProfileTables.degree s-s-3

theorem budget (s : Fin 54) (lower : 28≤s.val) :
    let d := C14ProfileTables.degree s.val
    let m := allowance s.val
    s.val+4≤4*d ∧ 10≤d-1 ∧ 12≤(d-1)+m ∧ 22≤2*(d-1)+m ∧
      9≤C14ProfileTables.links s.val-1+m ∧
      (s.val<42 → s.val-1<3*(d-1)+9) ∧
      (42≤s.val → 11≤d-1 ∧ 23≤2*(d-1)+m ∧ 8≤C14ProfileTables.links s.val-1) ∧
      7≤C14ProfileTables.links s.val-1 ∧ 49+3*(s.val-1)<11*(d-1)+60 := by
  revert lower s
  decide +kernel

theorem shorten : TeamC14CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ long roof qLong P Q apart i j gap enter leave standard noGrowth _
  obtain ⟨density,stock,_,_,_,small,_,_,thin⟩ := budget order lower
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ :=
    C14ShortenEight.shorten_with_reserve G minimum (by omega) (by omega) long roof P Q qLong apart standard noGrowth
  have early : p=11 → i.val+6=j.val → Fintype.card V<3*(C14ProfileTables.degree order.val-1)+9 := by
    intro full narrow
    rw [size]
    exact small (by omega)
  have final : ∃ r : Nat,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
      ∀ a b,P.vertex a≠R.vertex b := by
    by_cases short : r≤7
    · exact ⟨r,lo,short,R,first,last,fresh⟩
    have eq : r=8 := by omega
    subst r
    change R.vertex 0=Q.vertex 0 at first
    change R.vertex (Fin.last 8)=Q.vertex (Fin.last q) at last
    have h1 : G.Adj (P.vertex i) (R.vertex 0) := by rw [first];exact enter
    have h2 : G.Adj (R.vertex (Fin.last 8)) (P.vertex j) := by rw [last];exact leave
    by_cases low : p≤9
    · exact (noGrowth (C16Splice.insert G P R fresh i j (by omega) (by omega) (by omega) h1 h2)).elim
    obtain ⟨u,l,h,S,a,b,c⟩ := C14Eight.shorten (w:=j.val-i.val) G minimum P R fresh noGrowth i j
      (by omega) h1 h2 (by
        by_cases narrow : p=11 ∧ i.val+6=j.val
        · exact Or.inl ⟨narrow.1,by omega,early narrow.1 narrow.2⟩
        exact Or.inr ⟨by omega,by omega⟩)
    exact ⟨u,l,h,S,a.trans first,b.trans last,c⟩
  obtain ⟨u,l,h,S,a,b,c⟩ := final
  by_cases short : u≤j.val-i.val
  · exact ⟨u,l,short,S,a,b,c⟩
  have eq : u=7 := by omega
  subst u
  have h1 : G.Adj (P.vertex i) (S.vertex 0) := by rw [a];exact enter
  have h2 : G.Adj (S.vertex (Fin.last 7)) (P.vertex j) := by rw [b];exact leave
  by_cases low : p≤10
  · exact (noGrowth (C16Splice.insert G P S c i j (by omega) (by omega) (by omega) h1 h2)).elim
  have full : p=11 := by omega
  subst p
  obtain ⟨v,l',h',T,a',b',c'⟩ := C14Seven.shorten G minimum (early rfl (by omega)) P S c standard i j
    (by omega) h1 h2
  exact ⟨v,l',by omega,T,a'.trans a,b'.trans b,c'⟩

#print axioms shorten
end Erdos556External.TeamC14CloseDetour
