module
import all C14SevenGrid

namespace Erdos556External.C14Seven
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

private theorem firstRow : ∀ f : Fin 8,row f 0=0 := by decide +kernel
private theorem lastRow : ∀ f : Fin 8,row f 5=Fin.last 7 := by decide +kernel

theorem contact_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj (11+1)) (Q : Path G.Adj (7+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (i j : Fin 12) (gap : i.val+6=j.val)
    (left : G.Adj (P.vertex i) (Q.vertex 0))
    (right : G.Adj (Q.vertex (Fin.last 7)) (P.vertex j))
    (f : Fin 8) (edges : ∀ a b,adjacent f a b → G.Adj (Q.vertex a) (Q.vertex b))
    (approved : ∀ t : Fin 6,budgeted f t) :
    (∑ a : Fin 6,contacts P (Q.vertex (row f a)))+inside f ≤ 23 := by
  classical
  let t : Fin 6 := ⟨i.val,by omega⟩
  obtain ⟨mask,data,b,cert,verified,paid,roof⟩ := approved t
  let hit (x : Cell) := G.Adj (Q.vertex (row f (line x))) (P.vertex (col x))
  have ordered (x y : Cell) (hx : hit x) (hy : hit y) (less : (col x).val≤(col y).val)
      (bar : mask.testBit (idx (line x) (line y) ((col y).val-(col x).val))=true) : False := by
    let d : Fin 12 := ⟨(col y).val-(col x).val,by omega⟩
    let code := data[idx (line x) (line y) d.val]?.getD 0
    let r := code%8
    obtain ⟨pos,lo,hi,start,last,inj,next⟩ := verified (line x) (line y) d bar
    change r≤(col y).val-(col x).val at lo
    change (col y).val-(col x).val≤r+1 at hi
    change 0<(col y).val-(col x).val at pos
    let T : Path G.Adj (r+1) :=
      ⟨fun a=>Q.vertex (decode code a.val),Q.injective.comp inj,fun a=>edges _ _ (next a)⟩
    have enter : G.Adj (P.vertex (col x)) (T.vertex 0) := by
      change G.Adj (P.vertex (col x)) (Q.vertex (decode code 0))
      change decode code 0=row f (line x) at start
      rw [start]
      exact hx.symm
    have leave : G.Adj (T.vertex (Fin.last r)) (P.vertex (col y)) := by
      change G.Adj (Q.vertex (decode code r)) (P.vertex (col y))
      change decode code r=row f (line y) at last
      rw [last]
      exact hy
    have out (a : Fin 12) (z : Fin (r+1)) : P.vertex a≠T.vertex z := apart a _
    exact absent (bridge_detour P T out (col x) (col y) (by omega) (by omega) (by omega) enter leave)
  have free (x y : Cell) (hx : hit x) (hy : hit y) : conflict mask x y=false := by
    unfold conflict
    split
    · exact Bool.eq_false_iff.mpr (ordered x y hx hy (by change x.val%12≤y.val%12;omega))
    exact Bool.eq_false_iff.mpr (ordered y x hy hx (by change y.val%12≤x.val%12;omega))
  have startHit : hit (packed 0 ⟨t.val,by omega⟩) := by
    unfold hit
    rw [line_packed,col_packed,firstRow]
    exact left.symm
  have lastHit : hit (packed 5 ⟨t.val+6,by omega⟩) := by
    unfold hit
    rw [line_packed,col_packed,lastRow,show (⟨t.val+6,by omega⟩: Fin 12)=j from Fin.ext gap]
    exact right
  let S := Finset.univ.filter hit
  have small : S.card≤b := by
    refine C13ChordCover.sound (conflict mask) cert (pool mask t) b S paid ?_ ?_
    · intro x hx
      have h := (Finset.mem_filter.mp hx).2
      simp [pool,free _ _ h startHit,free _ _ h lastHit]
    intro x hx y hy
    exact free x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  let A := Σ a : Fin 6,{j : Fin 12 // G.Adj (Q.vertex (row f a)) (P.vertex j)}
  let emit (z : A) : S := ⟨packed z.1 z.2.val,by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    unfold hit
    rw [line_packed,col_packed]
    exact z.2.property⟩
  have once : Function.Injective emit := by
    rintro ⟨a,j,h⟩ ⟨a',j',h'⟩ eq
    have same : packed a j=packed a' j' := congrArg Subtype.val eq
    have rows := congrArg line same
    have cols := congrArg col same
    simp only [line_packed] at rows
    simp only [col_packed] at cols
    subst a'
    subst j'
    rfl
  have bound := Fintype.card_le_of_injective emit once
  dsimp only [A] at bound
  rw [Fintype.card_sigma,Fintype.card_coe] at bound
  apply le_trans _ roof
  exact Nat.add_le_add_right (bound.trans small) _

#print axioms contact_bound
end Erdos556External.C14Seven
