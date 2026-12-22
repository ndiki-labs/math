module
import all C12EightOuter
import all C14EightCount
import all C12EightSound

namespace Erdos556External.C12Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem core {V : Type u} [Fintype V] {δ p mode n budget : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (11-p)) (i j : Fin (p+1)) (gap : i.val+5=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 8)) (P.vertex j))
    (valid : verified p i.val mode n budget)
    (dimensions : (n=9 ∧ mode=0) ∨ (n=10 ∧ (mode=1 ∨ mode=2)))
    (chordA : mode=1 → G.Adj (Q.vertex 0) (Q.vertex 7))
    (chordB : mode=2 → G.Adj (Q.vertex 1) (Q.vertex 8))
    (neither : mode=0 → ¬G.Adj (Q.vertex 0) (Q.vertex 7) ∧ ¬G.Adj (Q.vertex 1) (Q.vertex 8))
    (cost : budget+3*Fintype.card V<n*δ+3*(p+10)) : Reduced P Q := by
  classical
  by_contra missing
  have jump (a b : Fin 9) (lo : a.val+2≤b.val) (hi : b.val≤a.val+6)
      (e : G.Adj (Q.vertex a) (Q.vertex b)) : False := by
    let T : Path G.Adj (1+1) := Erdos556.IndexedPaths.ofList [Q.vertex a,Q.vertex b]
      ⟨by simp [G.ne_of_adj e],.cons e (.single _)⟩ rfl
    obtain ⟨R,first,last,uses⟩ := PathSegmentSplice.replace_segment Q T (by decide) a b (by omega)
      rfl rfl (fun x low high _=>by omega)
    have up := b.isLt
    refine missing ⟨_,by omega,by omega,R,first,last,?_⟩
    intro k l
    rcases uses l with ⟨t,eq⟩|⟨t,low,high,_⟩
    · rw [eq]; exact apart _ _
    omega
  let F (x : Nat) := if h:x≤p then P.vertex ⟨x,by omega⟩
    else Q.vertex ⟨min (x-(p+1)) 8,by omega⟩
  have onP (a : Fin (p+1)) : F a.val=P.vertex a := by
    unfold F
    rw [dite_eq_left (show a.val≤p by omega)]
  have onQ (b : Fin 9) : F (p+1+b.val)=Q.vertex b := by
    unfold F
    rw [dite_eq_right (by omega : ¬p+1+b.val≤p)]
    exact congrArg Q.vertex (Fin.ext (by dsimp;omega))
  have onQ' (a : Nat) (lo : p<a) (hi : a≤p+9) : F a=Q.vertex ⟨a-(p+1),by omega⟩ := by
    unfold F
    rw [dite_eq_right (by omega : ¬a≤p)]
    exact congrArg Q.vertex (Fin.ext (by dsimp;omega))
  have separate (a b : Nat) (ha : a≤p+9) (hb : b≤p+9) (eq : F a=F b) : a=b := by
    unfold F at eq
    split at eq <;> split at eq
    · exact congrArg Fin.val (P.injective eq)
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    have same := congrArg Fin.val (Q.injective eq)
    dsimp only at same
    omega
  have backbone (a b : Nat) (step : known p i.val mode a b) : G.Adj (F a) (F b) := by
    rcases step with ⟨rfl,ne,lo⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
    · by_cases early : a<p
      · let t : Fin p := ⟨a,early⟩
        rw [show F a=P.vertex t.castSucc from onP t.castSucc,show F (a+1)=P.vertex t.succ from onP t.succ]
        exact P.step t
      let t : Fin 8 := ⟨a-(p+1),by omega⟩
      have eq : a=p+1+t.val := by unfold t;dsimp;omega
      rw [eq,show F (p+1+t.val)=Q.vertex t.castSucc from onQ t.castSucc,
        show p+1+t.val+1=p+1+t.succ.val from Nat.add_assoc _ _ _,onQ t.succ]
      exact Q.step t
    · rw [onP,show F (p+1)=Q.vertex 0 from onQ 0]
      exact enter
    · rw [gap,onP,show F (p+9)=Q.vertex (Fin.last 8) from onQ (Fin.last 8)]
      exact leave.symm
    · rw [show F (p+1)=Q.vertex 0 from onQ 0,show F (p+8)=Q.vertex 7 from onQ 7]
      exact chordA m
    rw [show F (p+2)=Q.vertex 1 from onQ 1,show F (p+9)=Q.vertex 8 from onQ 8]
    exact chordB m
  have drop (a b : Nat) (ha : a≤p+9) (hb : b≤p+9) (no : reject p mode a b)
      (e : G.Adj (F a) (F b)) : False := by
    rcases no with same|⟨low,lo,hi⟩|⟨low,lo,hi⟩|⟨m,other⟩
    · exact G.ne_of_adj e (congrArg F same)
    · rw [onQ' a low ha,onQ' b (by omega) hb] at e
      exact jump _ _ (by dsimp;omega) (by dsimp;omega) e
    · rw [onQ' b low hb,onQ' a (by omega) ha] at e
      exact jump _ _ (by dsimp;omega) (by dsimp;omega) e.symm
    have s0 : F (p+1)=Q.vertex 0 := onQ 0
    have s1 : F (p+2)=Q.vertex 1 := onQ 1
    have s7 : F (p+8)=Q.vertex 7 := onQ 7
    have s8 : F (p+9)=Q.vertex 8 := onQ 8
    rcases other with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [s0,s7] at e;exact (neither m).1 e
    · rw [s0,s7] at e;exact (neither m).1 e.symm
    · rw [s1,s8] at e;exact (neither m).2 e
    rw [s1,s8] at e;exact (neither m).2 e.symm
  let W (a : Fin n) := F (row p mode a.val)
  have rows (a : Fin n) : row p mode a.val≤p+9 := by unfold row;split_ifs <;> omega
  have inner := internal G P absent F (onP 0) (onP (Fin.last p)) separate backbone drop rows valid
  apply (Nat.not_le_of_lt cost)
  refine C14Eight.total G minimum P Q apart F onP onQ W inner ?_
  intro z
  have off : ∀ t,Q.vertex t≠z.val.val := fun t e=>z.property t (Subtype.ext e)
  have base (a : Fin n) (small : a.val<9) : W a=Q.vertex ⟨a.val,small⟩ := by
    unfold W row
    rw [ite_eq_left small]
    exact onQ ⟨a.val,small⟩
  have more (a : Fin n) (h : a.val=9) :
      W a=if mode=1 then Q.vertex 8 else Q.vertex 0 := by
    unfold W row
    rw [ite_eq_right (by omega : ¬a.val<9)]
    by_cases t : mode=1
    · rw [ite_eq_left t,ite_eq_left t];exact onQ 8
    rw [ite_eq_right t,ite_eq_right t];exact onQ 0
  refine outside G P Q apart missing z.val.val z.val.property off W base ?_ more
  rcases dimensions with h|⟨sz,m|m⟩
  · exact .inl h
  · exact .inr ⟨sz,.inl ⟨m,chordA m⟩⟩
  exact .inr ⟨sz,.inr ⟨m,chordB m⟩⟩

#print axioms core
end Erdos556External.C12Eight
