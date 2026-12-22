module
import all C12EightBookCheck

namespace Erdos556External.C12Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem audit_sound {p pivot mode u v x y c r m : Nat}
    (pass : audit p pivot mode u v x y c r m = true) :
    (∀ j≤r,digit c j≤p+9 ∧ m.testBit (digit c j)=false) ∧
    (∀ j k,j<k→k≤r→digit c j≠digit c k) ∧
    (∀ j<r,arc p pivot mode u v x y (digit c j) (digit c (j+1))) := by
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
      simp only [arc,known,or_assoc,and_assoc]
      exact step
    exact edges j (by omega)

theorem correct {p pivot mode u v x y c : Nat} (pass : valid p pivot mode u v x y c = true) :
    certified p pivot mode u v x y c := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨pos,hi⟩,start⟩,last⟩,pay⟩ := pass
  obtain ⟨seen,distinct,steps⟩ := audit_sound pay
  refine ⟨pos,hi,start,last,fun j=>(seen j.val (by omega)).1,?_,fun j=>steps j.val j.isLt⟩
  intro j k eq
  change digit c j.val=digit c k.val at eq
  by_cases smaller : j.val<k.val
  · exact (distinct j.val k.val smaller (by omega) eq).elim
  by_cases bigger : k.val<j.val
  · exact (distinct k.val j.val bigger (by omega) eq.symm).elim
  exact Fin.ext (by omega)

theorem internal {V : Type u} [Fintype V] {p pivot mode n budget : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (absent : ¬ExtendsBy P (11-p)) (F : Nat→V)
    (first : F 0=P.vertex 0) (last : F p=P.vertex (Fin.last p))
    (separate : ∀ a b,a≤p+9→b≤p+9→F a=F b→a=b)
    (backbone : ∀ a b,known p pivot mode a b→G.Adj (F a) (F b))
    (drop : ∀ a b,a≤p+9→b≤p+9 → reject p mode a b→¬G.Adj (F a) (F b))
    (rows : ∀ a : Fin n,row p mode a.val≤p+9)
    (checked : verified p pivot mode n budget) :
    (∑ a : Fin n,Fintype.card {b : Fin (p+10) // G.Adj (F (row p mode a.val)) (F b.val)})≤budget := by
  classical
  obtain ⟨kill,book,groups,ok⟩ := checked
  let hit (a : Nat) := G.Adj (F (source p mode a)) (F (target p a))
  have incompatible (a b c : Nat) (ha : hit a) (hb : hit b) (ticket : cellOK p pivot mode a b c=true) : False := by
    obtain ⟨pos,hi,start,stop,range,once,next⟩ := correct ticket
    let r:=p+c%4
    let path (k : Fin (r+1)) := F (digit c k.val)
    have inj : Function.Injective path :=
      fun j k eq=>once (separate _ _ (range j) (range k) eq)
    have step (k : Fin r) : G.Adj (path k.castSucc) (path k.succ) := by
      change G.Adj (F (digit c k.val)) (F (digit c (k.val+1)))
      rcases next k with e|e|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩
      · exact backbone _ _ e
      · exact (backbone _ _ e).symm
      · rw [l,h];exact ha
      · rw [l,h];exact ha.symm
      · rw [l,h];exact hb
      rw [l,h];exact hb.symm
    refine absent ⟨c%4,pos,by omega,⟨path,inj,step⟩,?_,?_⟩
    · exact (congrArg F start).trans first
    exact (congrArg F stop).trans last
  let S := (Finset.range (n*(p+10))).filter hit
  have small : S.card≤budget := by
    refine C13ChordCover.sound (conflict p pivot mode book) (.cover groups) (pool p pivot mode n kill) budget S ok ?_ ?_
    · intro x hx
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp hx
      have lt := Finset.mem_range.mp mem
      let a : Fin n := ⟨x/(p+10),(Nat.div_lt_iff_lt_mul (by omega)).mpr lt⟩
      have keep : ¬reject p mode (source p mode x) (target p x) :=
        fun r=>drop _ _ (rows a) (Nat.le_of_lt_succ (Nat.mod_lt x (by omega : 0<p+10))) r h
      have stay : cellOK p pivot mode x x (readN kill x)=false :=
        Bool.eq_false_iff.mpr (incompatible _ _ _ h h)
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
  let A := Σ a : Fin n,{b : Fin (p+10) // G.Adj (F (row p mode a.val)) (F b.val)}
  let pack (a : Fin n) (b : Fin (p+10)) := b.val+(p+10)*a.val
  have left (a : Fin n) (b : Fin (p+10)) : pack a b/(p+10)=a.val := by
    unfold pack
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt b.isLt,zero_add]
  have right (a : Fin n) (b : Fin (p+10)) : pack a b%(p+10)=b.val := by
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
    have rows : a=c := Fin.ext ((left a b).symm.trans ((congrArg (·/(p+10)) same).trans (left c d)))
    have cols : b=d := Fin.ext ((right a b).symm.trans ((congrArg (·%(p+10)) same).trans (right c d)))
    subst c;subst d;rfl
  have card := Fintype.card_le_of_injective emit once
  dsimp only [A] at card
  rw [Fintype.card_sigma,Fintype.card_coe] at card
  exact card.trans small

#print axioms internal
end Erdos556External.C12Eight
