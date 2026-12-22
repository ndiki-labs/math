module
import all C10SevenSound
import all C10SevenCount

namespace Erdos556External.C10Seven
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u

private theorem exactBit {x y : Nat} (lit : (1 <<< x : Nat).testBit y=true) : x=y := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero] at lit
  omega

private theorem useChain {V : Type u} {p pivot mask : Nat} (G : SimpleGraph V) (F : Nat→V)
    (small : p≤7) (start : G.Adj (F 0) (F 1))
    (prove : ∀ h k mask, verified p pivot h k mask →
      (∀ a b,a≤p+8→b≤p+8 → reject mask a b→¬G.Adj (F a) (F b)) → ¬G.Adj (F h) (F k))
    (chain : Chain p pivot mask)
    (clear : ∀ a b,a≤p+8→b≤p+8 → reject mask a b→¬G.Adj (F a) (F b)) : False := by
  induction chain with
  | stop proof => exact prove _ _ _ proof clear start
  | @next mask h k proof _ ih =>
    have deny := prove h k mask proof clear
    obtain ⟨_,_,_,_,_,_,hh,hk,_⟩ := proof
    apply ih
    intro a b ha hb block adj
    rcases block with same|bit
    · exact G.ne_of_adj adj (congrArg F same)
    simp only [mark,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with prev|ab|ba
    · exact clear a b ha hb (.inr prev) adj
    · have eq := exactBit ab
      rw [show a=h by omega, show b=k by omega] at adj
      exact deny adj
    have eq := exactBit ba
    rw [show a=k by omega, show b=h by omega] at adj
    exact deny adj.symm

private theorem cost {p n δ N : Nat} (long : 5≤p) (ord : N≤3*δ+8) (margin : N+1≤4*δ)
    (stock : 6≤δ) (many : 3≤n) : budget p n+N<n*δ+(p+9) := by
  unfold budget
  by_cases e : n=3
  · rw [e,ite_eq_left rfl]
    omega
  rw [ite_eq_right e]
  have paid := Nat.mul_le_mul_right (n-4) stock
  have eq : δ*(n-4)+δ*4=n*δ := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega),Nat.mul_comm]
  omega

private theorem outside {V : Type u} [Fintype V] {p pivot h k n rows : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (7+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (9-p)) (missing : ¬Reduced P Q) (F : Nat→V)
    (first : F 0=P.vertex 0) (last : F p=P.vertex (Fin.last p))
    (enter : F (p+1)=Q.vertex 0) (leave : F (p+8)=Q.vertex (Fin.last 7))
    (offP : ∀ a,p<a→a≤p+8→∀ j,P.vertex j≠F a)
    (separate : ∀ a b,a≤p+8→b≤p+8→F a=F b→a=b)
    (backbone : ∀ a b,known p pivot h k a b→G.Adj (F a) (F b))
    (small : pivot+4≤p) (hh : h≤p+8) (hk : k≤p+8)
    (smallRow : ∀ a : Fin n,row rows a.val≤p+8)
    (ext : Array Nat)
    (paid : ∀ a b : Fin n,a.val<b.val→
      valid p pivot h k (row rows a.val) (p+9) (row rows b.val) (p+9) (p+9)
        (readN ext (a.val*n+b.val))=true)
    (z : Exterior P Q apart) (free : ∀ a,a≤p+8→F a≠z.val.val) :
    Fintype.card {a : Fin n // G.Adj (F (row rows a.val)) z.val.val}≤1 := by
  classical
  let D (a : Nat) := if a=p+9 then z.val.val else F a
  have before (a : Nat) (low : a≤p+8) : D a=F a := ite_eq_right (by omega)
  have terminal : D (p+9)=z.val.val := ite_eq_left rfl
  have away (a : Nat) (lo : p<a) (hi : a≤p+9) (j : Fin (p+1)) : P.vertex j≠D a := by
    by_cases e : a=p+9
    · rw [e,terminal]
      exact z.val.property j
    rw [before _ (by omega)]
    exact offP _ lo (by omega) j
  have diff (a b : Nat) (ha : a≤p+9) (hb : b≤p+9) (eq : D a=D b) : a=b := by
    by_cases ea : a=p+9
    · by_cases eb : b=p+9
      · omega
      rw [ea,terminal,before _ (by omega : b≤p+8)] at eq
      exact (free b (by omega) eq.symm).elim
    rw [before _ (by omega : a≤p+8)] at eq
    by_cases eb : b=p+9
    · rw [eb,terminal] at eq
      exact (free a (by omega) eq).elim
    rw [before _ (by omega : b≤p+8)] at eq
    exact separate _ _ (by omega) (by omega) eq
  have base (a b : Nat) (edge : known p pivot h k a b) : G.Adj (D a) (D b) := by
    obtain ⟨ha,hb⟩ : a≤p+8 ∧ b≤p+8 := by unfold known at edge; omega
    rw [before _ ha,before _ hb]
    exact backbone _ _ edge
  let A := {a : Fin n // G.Adj (F (row rows a.val)) z.val.val}
  have clash (a b : A) (lt : a.val.val<b.val.val) : False := by
    refine impossible (c:=readN ext (a.val.val*n+b.val.val)) (u:=row rows a.val.val) (v:=p+9)
      (x:=row rows b.val.val) (y:=p+9) G P Q absent missing D
      ((before 0 (by omega)).trans first) ((before p (by omega)).trans last)
      ((before (p+1) (by omega)).trans enter) ((before (p+8) (by omega)).trans leave)
      away diff base ?_ ?_ (paid _ _ lt)
    · rw [before _ (smallRow a.val),terminal];exact a.property
    rw [before _ (smallRow b.val),terminal];exact b.property
  refine (Fintype.card_le_of_injective (fun _ : A=>(0 : Fin 1)) ?_).trans_eq (Fintype.card_fin _)
  intro a b _
  rcases lt_trichotomy a.val.val b.val.val with lt|eq|gt
  · exact (clash a b lt).elim
  · exact Subtype.ext (Fin.ext eq)
  exact (clash b a gt).elim

theorem core {V : Type u} [Fintype V] {δ p : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (7+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P (9-p)) (i j : Fin (p+1)) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0))
    (leave : G.Adj (Q.vertex (Fin.last 7)) (P.vertex j))

    (long : 5≤p) (short : p≤7) (ord : Fintype.card V≤3*δ+8) (margin : Fintype.card V+1≤4*δ)
    (stock : 6≤δ) (chain : Chain p i.val 0) : Reduced P Q := by
  classical
  by_contra missing
  let F (x : Nat) := if h:x≤p then P.vertex ⟨x,by omega⟩
    else Q.vertex ⟨min (x-(p+1)) 7,by omega⟩
  have onP (a : Fin (p+1)) : F a.val=P.vertex a := by
    unfold F
    rw [dite_eq_left (show a.val≤p by omega)]
  have onQ (b : Fin 8) : F (p+1+b.val)=Q.vertex b := by
    unfold F
    rw [dite_eq_right (by omega : ¬p+1+b.val≤p)]
    exact congrArg Q.vertex (Fin.ext (by dsimp;omega))
  have onQ' (a : Nat) (lo : p<a) (hi : a≤p+8) : F a=Q.vertex ⟨a-(p+1),by omega⟩ := by
    unfold F
    rw [dite_eq_right (by omega : ¬a≤p)]
    exact congrArg Q.vertex (Fin.ext (by dsimp;omega))
  have separate (a b : Nat) (ha : a≤p+8) (hb : b≤p+8) (eq : F a=F b) : a=b := by
    unfold F at eq
    split at eq <;> split at eq
    · exact congrArg Fin.val (P.injective eq)
    · exact (apart _ _ eq).elim
    · exact (apart _ _ eq.symm).elim
    have same := congrArg Fin.val (Q.injective eq)
    dsimp only at same
    omega

  have offP (a : Nat) (lo : p<a) (hi : a≤p+8) (r : Fin (p+1)) : P.vertex r≠F a := by
    rw [onQ' a lo hi]
    exact apart _ _
  have initial : G.Adj (F 0) (F 1) := by
    let t : Fin p := ⟨0,by omega⟩
    rw [show F 0=P.vertex t.castSucc from onP t.castSucc,show F 1=P.vertex t.succ from onP t.succ]
    exact P.step t
  refine useChain G F short initial ?_ chain ?_
  · intro h k mask proof drop edge
    obtain ⟨n,rows,ext,kill,book,groups,hh,hk,many,smallRow,paid,ok⟩ := proof
    have backbone (a b : Nat) (step : known p i.val h k a b) : G.Adj (F a) (F b) := by
      rcases step with ⟨rfl,ne,lo⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · by_cases early : a<p
        · let t : Fin p := ⟨a,early⟩
          rw [show F a=P.vertex t.castSucc from onP t.castSucc,show F (a+1)=P.vertex t.succ from onP t.succ]
          exact P.step t
        let t : Fin 7 := ⟨a-(p+1),by omega⟩
        have eq : a=p+1+t.val := by unfold t;dsimp;omega
        rw [eq,show F (p+1+t.val)=Q.vertex t.castSucc from onQ t.castSucc,
          show p+1+t.val+1=p+1+t.succ.val from Nat.add_assoc _ _ _,onQ t.succ]
        exact Q.step t
      · rw [onP,show F (p+1)=Q.vertex 0 from onQ 0]
        exact enter
      · rw [gap,onP,show F (p+8)=Q.vertex (Fin.last 7) from onQ (Fin.last 7)]
        exact leave.symm
      exact edge
    have inner := internal G P Q absent missing F (onP 0) (onP (Fin.last p)) (onQ 0)
      (onQ (Fin.last 7)) offP separate backbone drop smallRow kill book groups ok
    apply Nat.not_le_of_lt (cost long ord margin stock many)
    have tally := total G minimum P Q apart F onP onQ (fun a : Fin n=>F (row rows a.val)) inner
    have outer (z : Exterior P Q apart) :
        Fintype.card {a : Fin n // G.Adj (F (row rows a.val)) z.val.val}≤1 := by
      refine outside G P Q apart absent missing F (onP 0) (onP (Fin.last p)) (onQ 0)
        (onQ (Fin.last 7)) offP separate backbone (by omega) hh hk smallRow ext paid z ?_
      intro a ha
      by_cases lo : a≤p
      · rw [show F a=P.vertex ⟨a,by omega⟩ from onP ⟨a,by omega⟩]
        exact z.val.property _
      rw [onQ' a (by omega) ha]
      exact fun e=>z.property _ (Subtype.ext e)
    simpa only [one_mul] using tally outer
  intro a b _ _ block edge
  rcases block with same|bit
  · exact G.ne_of_adj edge (congrArg F same)
  simp at bit

#print axioms core
end Erdos556External.C10Seven
