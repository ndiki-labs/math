module
import all C12SevenBookCheck

namespace Erdos556External.C12Seven
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem audit_sound {p pivot h k u v x y lo hi c r m : Nat}
    (pass : audit p pivot h k u v x y lo hi c r m = true) :
    (∀ j≤r,(lo≤digit c j ∧ digit c j≤hi) ∧ m.testBit (digit c j)=false) ∧
    (∀ j k,j<k→k≤r→digit c j≠digit c k) ∧
    (∀ j<r,arc p pivot h k u v x y (digit c j) (digit c (j+1))) := by
  induction r generalizing m with
  | zero =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at pass
    refine ⟨?_,fun j k lt le=>by omega,fun j lt=>by omega⟩
    intro j lo
    rw [show j=0 by omega]
    exact pass
  | succ r ih =>
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at pass
    obtain ⟨⟨⟨inside,fresh⟩,step⟩,prior⟩ := pass
    obtain ⟨seen,diff,edges⟩ := ih prior
    have earlier (j : Nat) (h : j≤r) : m.testBit (digit c j)=false ∧ digit c j≠digit c (r+1) := by
      have missing := (seen j h).2
      rw [Nat.testBit_or,Bool.or_eq_false_iff] at missing
      refine ⟨missing.1,?_⟩
      intro eq
      have wrong := missing.2
      rw [eq] at wrong
      simp [Nat.testBit_shiftLeft] at wrong
    refine ⟨?_,?_,?_⟩
    · intro j le
      by_cases h : j=r+1
      · rw [h];exact ⟨inside,fresh⟩
      exact ⟨(seen j (by omega)).1,(earlier j (by omega)).1⟩
    · intro j k h l
      by_cases last : k=r+1
      · rw [last];exact (earlier j (by omega)).2
      exact diff j k h (by omega)
    intro j lt
    by_cases last : j=r
    · subst j
      simp only [checkStep,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at step
      simp only [or_assoc,and_assoc] at step
      simp only [arc,known,or_assoc]
      exact step
    exact edges j (by omega)


def Reduced {V : Type u} {p : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1))
    (Q : Path G.Adj (7+1)) : Prop :=
  ∃ r,3≤r ∧ r≤6 ∧ ∃ R : Path G.Adj (r+1),
    R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 7) ∧
    ∀ i j,P.vertex i≠R.vertex j

theorem impossible {V : Type u} {p pivot h k u v x y hi c : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (7+1))
    (absent : ¬ExtendsBy P (11-p)) (missing : ¬Reduced P Q) (F : Nat→V)
    (first : F 0=P.vertex 0) (last : F p=P.vertex (Fin.last p))
    (enter : F (p+1)=Q.vertex 0) (leave : F (p+8)=Q.vertex (Fin.last 7))
    (outside : ∀ a,p<a→a≤hi→∀ j,P.vertex j≠F a)
    (separate : ∀ a b,a≤hi→b≤hi→F a=F b→a=b)
    (backbone : ∀ a b,known p pivot h k a b→G.Adj (F a) (F b))
    (ha : G.Adj (F u) (F v)) (hb : G.Adj (F x) (F y))
    (pass : valid p pivot h k u v x y hi c = true) : False := by
  have create (r lo : Nat) (pay : audit p pivot h k u v x y lo hi c r 0=true) :
      ∃ T : Path G.Adj (r+1), (∀ j,T.vertex j=F (digit c j.val)) ∧
        ∀ j≤r,lo≤digit c j ∧ digit c j≤hi := by
    obtain ⟨seen,distinct,edges⟩ := audit_sound pay
    let path (j : Fin (r+1)) := F (digit c j.val)
    have inj : Function.Injective path := by
      intro a b eq
      have same := separate _ _ (seen a.val (by omega)).1.2 (seen b.val (by omega)).1.2 eq
      by_cases lr : a.val<b.val
      · exact (distinct _ _ lr (by omega) same).elim
      by_cases rl : b.val<a.val
      · exact (distinct _ _ rl (by omega) same.symm).elim
      exact Fin.ext (by omega)
    have step (j : Fin r) : G.Adj (path j.castSucc) (path j.succ) := by
      change G.Adj (F (digit c j.val)) (F (digit c (j.val+1)))
      rcases edges j.val j.isLt with e|e|⟨l,g⟩|⟨l,g⟩|⟨l,g⟩|⟨l,g⟩
      · exact backbone _ _ e
      · exact (backbone _ _ e).symm
      · rw [l,g];exact ha
      · rw [l,g];exact ha.symm
      · rw [l,g];exact hb
      rw [l,g];exact hb.symm
    exact ⟨⟨path,inj,step⟩,fun _=>rfl,fun j le=>(seen j le).1⟩
  simp only [valid] at pass
  split at pass
  · rename_i start
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at pass
    obtain ⟨⟨⟨pos,stop⟩,endp⟩,pay⟩ := pass
    let d:=c%16-p
    have eq : c%16=p+d := by unfold d;omega
    rw [eq] at pay endp
    obtain ⟨T,reprT,_⟩ := create _ _ pay
    refine absent ⟨d,by omega,by omega,T,?_,?_⟩
    · exact (reprT 0).trans ((congrArg F start).trans first)
    exact (reprT _).trans ((congrArg F endp).trans last)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨pos,stop⟩,start⟩,endp⟩,pay⟩ := pass
  obtain ⟨T,reprT,rangeT⟩ := create _ _ pay
  refine missing ⟨_,pos,stop,T,?_,?_,?_⟩
  · exact (reprT 0).trans ((congrArg F start).trans enter)
  · exact (reprT _).trans ((congrArg F endp).trans leave)
  intro i j
  rw [reprT j]
  have lim := rangeT j.val (by omega)
  exact outside _ lim.1 lim.2 i

theorem internal {V : Type u} [Fintype V] {p pivot h k n rows mask : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (7+1))
    (absent : ¬ExtendsBy P (11-p)) (missing : ¬Reduced P Q) (F : Nat→V)
    (first : F 0=P.vertex 0) (last : F p=P.vertex (Fin.last p))
    (enter : F (p+1)=Q.vertex 0) (leave : F (p+8)=Q.vertex (Fin.last 7))
    (outside : ∀ a,p<a→a≤p+8→∀ j,P.vertex j≠F a)
    (separate : ∀ a b,a≤p+8→b≤p+8→F a=F b→a=b)
    (backbone : ∀ a b,known p pivot h k a b→G.Adj (F a) (F b))
    (drop : ∀ a b,a≤p+8→b≤p+8 → reject mask a b→¬G.Adj (F a) (F b))
    (smallRow : ∀ a : Fin n,row rows a.val≤p+8)
    (kill book : Array Nat) (groups : List (List Nat))
    (ok : C13ChordCover.checked (conflict p pivot h k rows book) (pool p pivot h k rows n mask kill)
      (budget p n) (.cover groups)=true) :
    (∑ a : Fin n,Fintype.card {b : Fin (p+9) // G.Adj (F (row rows a.val)) (F b.val)})≤budget p n := by
  classical
  let hit (a : Nat) := G.Adj (F (source p rows a)) (F (target p a))
  have incompatible (a b c : Nat) (ha : hit a) (hb : hit b) (ticket : cellOK p pivot h k rows a b c=true) : False :=
    impossible (c:=c) G P Q absent missing F first last enter leave outside separate backbone ha hb ticket
  let S := (Finset.range (n*(p+9))).filter hit
  have small : S.card≤(budget p n) := by
    refine C13ChordCover.sound (conflict p pivot h k rows book) (.cover groups) (pool p pivot h k rows n mask kill) (budget p n) S ok ?_ ?_
    · intro x hx
      obtain ⟨mem,hitX⟩ := Finset.mem_filter.mp hx
      have lt := Finset.mem_range.mp mem
      let a : Fin n := ⟨x/(p+9),(Nat.div_lt_iff_lt_mul (by omega)).mpr lt⟩
      have keep : ¬reject mask (source p rows x) (target p x) :=
        fun r=>drop _ _ (smallRow a) (Nat.le_of_lt_succ (Nat.mod_lt x (by omega : 0<p+9))) r hitX
      have stay : cellOK p pivot h k rows x x (readN kill x)=false :=
        Bool.eq_false_iff.mpr (incompatible _ _ _ hitX hitX)
      simp [pool,lt,keep,stay]
    intro x hx y hy
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    apply Bool.eq_false_iff.mpr
    intro eq
    unfold conflict at eq
    by_cases order : x≤y
    · rw [min_eq_left order,max_eq_right order] at eq
      exact incompatible _ _ _ a b eq
    rw [min_eq_right (by omega : y≤x),max_eq_left (by omega : y≤x)] at eq
    exact incompatible _ _ _ b a eq
  let A := Σ a : Fin n,{b : Fin (p+9) // G.Adj (F (row rows a.val)) (F b.val)}
  let pack (a : Fin n) (b : Fin (p+9)) := b.val+(p+9)*a.val
  have left (a : Fin n) (b : Fin (p+9)) : pack a b/(p+9)=a.val := by
    unfold pack
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt b.isLt,zero_add]
  have right (a : Fin n) (b : Fin (p+9)) : pack a b%(p+9)=b.val := by
    unfold pack
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]
  let emit (z : A) : S := ⟨pack z.1 z.2.val,by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
    · exact (Nat.div_lt_iff_lt_mul (by omega)).mp (by rw [left];exact z.1.isLt)
    unfold hit source target
    rw [left,right]
    exact z.2.property⟩
  have once : Function.Injective emit := by
    rintro ⟨a,b,h⟩ ⟨c,d,g⟩ eq
    have same : pack a b=pack c d := congrArg Subtype.val eq
    have rows : a=c := Fin.ext ((left a b).symm.trans ((congrArg (·/(p+9)) same).trans (left c d)))
    have cols : b=d := Fin.ext ((right a b).symm.trans ((congrArg (·%(p+9)) same).trans (right c d)))
    subst c;subst d;rfl
  have card := Fintype.card_le_of_injective emit once
  dsimp only [A] at card
  rw [Fintype.card_sigma,Fintype.card_coe] at card
  exact card.trans small

#print axioms internal
end Erdos556External.C12Seven
