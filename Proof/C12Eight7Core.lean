module
import all C12Eight7Extra
import all C14EightCount
import all C12Eight7Sound

namespace Erdos556External.C12Eight7
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open ThreeSegmentFan (Exterior)
open C14Eight (known reject row verified bound total)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem core {V : Type u} [Fintype V] {δ p w n budget : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (11-p)) (i j : Fin (p+1)) (gap : i.val+w=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 8)) (P.vertex j))
    (valid : verified p w i.val n budget)
    (shape : n=11 ∧ p=7 ∧ w=5)
    (cost : budget+3*Fintype.card V<n*δ+3*(p+10)) :
    ∃ r,3≤r ∧ r≤7 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 8) ∧
      ∀ i j,P.vertex i≠R.vertex j := by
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
  have backbone (a b : Nat) (step : known p w i.val a b) : G.Adj (F a) (F b) := by
    rcases step with ⟨rfl,ne,lo⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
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
    rw [gap,onP,show F (p+9)=Q.vertex (Fin.last 8) from onQ (Fin.last 8)]
    exact leave.symm
  have drop (a b : Nat) (ha : a≤p+9) (hb : b≤p+9) (no : reject p a b)
      (e : G.Adj (F a) (F b)) : False := by
    rcases no with same|⟨low,lo,hi⟩|⟨low,lo,hi⟩
    · exact G.ne_of_adj e (congrArg F same)
    · rw [onQ' a low ha,onQ' b (by omega) hb] at e
      exact jump _ _ (by dsimp;omega) (by dsimp;omega) e
    rw [onQ' b low hb,onQ' a (by omega) ha] at e
    exact jump _ _ (by dsimp;omega) (by dsimp;omega) e.symm
  let W (a : Fin n) := F (row p i.val a.val)
  have rows (a : Fin n) : row p i.val a.val≤p+9 := by unfold row;split <;> omega
  have inner := internal7 G P shape.2.1 absent F (onP 0) (onP (Fin.last p)) separate backbone drop rows valid
  apply (Nat.not_le_of_lt cost)
  refine total G minimum P Q apart F onP onQ W inner ?_
  intro z
  have off : ∀ t,Q.vertex t≠z.val.val := fun t e=>z.property t (Subtype.ext e)
  have base (a : Fin n) (small : a.val<9) : W a=Q.vertex ⟨a.val,small⟩ := by
    unfold W row
    rw [ite_eq_left small]
    exact onQ ⟨a.val,small⟩
  have more (a : Fin n) (large : 9≤a.val) :
      W a=P.vertex ⟨i.val+(a.val-6),by omega⟩ := by
    unfold W row
    rw [ite_eq_right (by omega : ¬a.val<9)]
    exact onP ⟨i.val+(a.val-6),by omega⟩
  refine bound (by omega) (fun a=>G.Adj (W a) z.val.val) ?_ ?_ ?_
  · intro a b left right lo hi limit
    rw [base a (by omega)] at left
    rw [base b limit] at right
    obtain ⟨r,_,lower,short,R,first,last,support⟩ :=
      PathSegmentSplice.fresh_shortcut Q ⟨a.val,by omega⟩ ⟨b.val,limit⟩
        (by dsimp;omega) (by dsimp;omega) z.val.val off left right.symm
    refine missing ⟨r,lower,by omega,R,first,last,?_⟩
    intro a b
    rcases support b with ⟨t,eq⟩|eq
    · rw [eq];exact apart _ _
    rw [eq];exact z.val.property _
  · intro a b left right large small deny
    rw [more a large] at left
    rw [base b small] at right
    have mode : p=7 ∧ w=5 := by omega
    refine extra G P Q apart absent i j gap mode enter leave z.val.val z.val.property off ⟨i.val+(a.val-6),by omega⟩
      (a.val-6) rfl left ⟨b.val,small⟩ right ?_
    unfold C14Eight.denied at deny
    rcases deny with ⟨d,h⟩|⟨d,h⟩
    · exact .inl ⟨d,h.imp (fun e=>Fin.ext e) (fun r=>r.imp (fun e=>Fin.ext e)
        (fun s=>s.imp (fun e=>Fin.ext e) (fun e=>Fin.ext e)))⟩
    exact .inr ⟨d,h.imp (fun e=>Fin.ext e) (fun r=>r.imp (fun e=>Fin.ext e)
      (fun s=>s.imp (fun e=>Fin.ext e) (fun e=>Fin.ext e)))⟩
  intro a b left right ha hb
  rw [more a (by omega)] at left
  rw [more b (by omega)] at right
  exact distinct_extra G P absent (by omega) z.val.val z.val.property _ _ (by dsimp;omega) left right

#print axioms core
end Erdos556External.C12Eight7
