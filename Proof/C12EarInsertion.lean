module
import all C12CliqueEar

/-! Christian Hissibini, private. Inserting a fresh exterior vertex
between consecutive contacts enlarges an actual ear by one edge. -/
namespace Erdos556External.C12EarInsertion

open RamseyC12 C12CliqueEar
set_option autoImplicit false

theorem insert_between {n r k : Nat} {G : Graph n} {f : Fin r→Fin n} {kp : 1≤k}
    (A : Ear G f k kp) (x : Fin n) (off : ∀ j,x≠f j) (fresh : ∀ i,x≠A.interior i)
    (i j : Fin k) (next : j.val=i.val+1)
    (ix : G.adj (A.interior i) x=true) (xj : G.adj x (A.interior j)=true) :
    Nonempty (Ear G f (k+1) (by omega)) := by
  let cut := j.val
  have positive : 0<cut := by omega
  have bound : cut<k := j.isLt
  let word (a : Fin (k+1)) : Fin n :=
    if lo : a.val<cut then A.interior ⟨a.val,by omega⟩
    else if same : a.val=cut then x
    else A.interior ⟨a.val-1,by have := a.isLt;omega⟩
  have atLow (a : Fin (k+1)) (lo : a.val<cut) : word a=A.interior ⟨a.val,by omega⟩ := dite_eq_left lo
  have atMid (a : Fin (k+1)) (same : a.val=cut) : word a=x :=
    (dite_eq_right (show ¬a.val<cut by omega)).trans (dite_eq_left same)
  have atHigh (a : Fin (k+1)) (hi : cut<a.val) :
      word a=A.interior ⟨a.val-1,by have := a.isLt;omega⟩ :=
    (dite_eq_right (show ¬a.val<cut by omega)).trans (dite_eq_right (show a.val≠cut by omega))
  have positions (a : Fin (k+1)) : a.val<cut ∨ a.val=cut ∨ cut<a.val := by omega
  refine ⟨⟨A.start,A.finish,A.different,word,?_,?_,?_,?_,?_⟩⟩
  · intro a b eq
    rcases positions a with ha | ha | ha <;> rcases positions b with hb | hb | hb
    · rw [atLow a ha,atLow b hb] at eq
      exact Fin.ext (congrArg (fun t : Fin k=>t.val) (A.distinct eq))
    · rw [atLow a ha,atMid b hb] at eq
      exact (fresh _ eq.symm).elim
    · rw [atLow a ha,atHigh b hb] at eq
      have same := congrArg (fun t : Fin k=>t.val) (A.distinct eq)
      change a.val=b.val-1 at same
      omega
    · rw [atMid a ha,atLow b hb] at eq
      exact (fresh _ eq).elim
    · exact Fin.ext (ha.trans hb.symm)
    · rw [atMid a ha,atHigh b hb] at eq
      exact (fresh _ eq).elim
    · rw [atHigh a ha,atLow b hb] at eq
      have same := congrArg (fun t : Fin k=>t.val) (A.distinct eq)
      change a.val-1=b.val at same
      omega
    · rw [atHigh a ha,atMid b hb] at eq
      exact (fresh _ eq.symm).elim
    rw [atHigh a ha,atHigh b hb] at eq
    have same := congrArg (fun t : Fin k=>t.val) (A.distinct eq)
    change a.val-1=b.val-1 at same
    exact Fin.ext (by omega)
  · intro a b
    rcases positions a with lo | same | hi
    · rw [atLow a lo]
      exact A.outside _ _
    · rw [atMid a same]
      exact off b
    rw [atHigh a hi]
    exact A.outside _ _
  · rw [atLow _ (by change 0<cut;omega)]
    exact A.enters
  · intro a b hop
    rcases positions b with lo | same | hi
    · rw [atLow a (by omega),atLow b lo]
      exact A.steps _ _ hop
    · rw [atLow a (by omega),atMid b same]
      have h : (⟨a.val,by omega⟩ : Fin k)=i := Fin.ext (by change a.val=i.val;change b.val=j.val at same;omega)
      rw [h]
      exact ix
    by_cases join : a.val=cut
    · rw [atMid a join,atHigh b hi]
      have h : (⟨b.val-1,by have := b.isLt;omega⟩ : Fin k)=j :=
        Fin.ext (by change b.val-1=j.val;change a.val=j.val at join;omega)
      rw [h]
      exact xj
    rw [atHigh a (by omega),atHigh b hi]
    exact A.steps _ _ (by change b.val-1=(a.val-1)+1;omega)
  rw [atHigh _ (by change cut<k+1-1;omega)]
  have last : (⟨k+1-1-1,by omega⟩ : Fin k)=⟨k-1,by omega⟩ := Fin.ext (by simp)
  rw [last]
  exact A.leaves

#print axioms insert_between

end Erdos556External.C12EarInsertion
