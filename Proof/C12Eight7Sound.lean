module
import all C14EightSound

namespace Erdos556External.C12Eight7
open Erdos556External.C14Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

theorem internal7 {V : Type u} [Fintype V] {p w i n budget : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (short : p=7) (absent : ¬ExtendsBy P (11-p)) (F : Nat→V)
    (first : F 0=P.vertex 0) (last : F p=P.vertex (Fin.last p))
    (separate : ∀ a b,a≤p+9→b≤p+9→F a=F b→a=b)
    (backbone : ∀ a b,known p w i a b→G.Adj (F a) (F b))
    (drop : ∀ a b,a≤p+9→b≤p+9 → reject p a b→¬G.Adj (F a) (F b))
    (rows : ∀ a : Fin n,row p i a.val≤p+9)
    (checked : verified p w i n budget) :
    (∑ a : Fin n,Fintype.card {b : Fin (p+10) // G.Adj (F (row p i a.val)) (F b.val)})≤budget := by
  classical
  obtain ⟨kill,book,groups,ok⟩ := checked
  let hit (a : Nat) := G.Adj (F (source p i a)) (F (target p a))
  have incompatible (a b c : Nat) (ha : hit a) (hb : hit b) (ticket : cellOK p w i a b c=true) : False := by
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
    refine C13ChordCover.sound (conflict p w i book) (.cover groups) (pool p w i n kill) budget S ok ?_ ?_
    · intro x hx
      obtain ⟨mem,h⟩ := Finset.mem_filter.mp hx
      have lt := Finset.mem_range.mp mem
      let a : Fin n := ⟨x/(p+10),(Nat.div_lt_iff_lt_mul (by omega)).mpr lt⟩
      have keep : ¬reject p (source p i x) (target p x) :=
        fun r=>drop _ _ (rows a) (Nat.le_of_lt_succ (Nat.mod_lt x (by omega : 0<p+10))) r h
      have stay : cellOK p w i x x (readN kill x)=false :=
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
  let A := Σ a : Fin n,{b : Fin (p+10) // G.Adj (F (row p i a.val)) (F b.val)}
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

#print axioms internal7
end Erdos556External.C12Eight7
