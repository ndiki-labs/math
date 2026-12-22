module
public meta import Lean.PrivateName
import all C32ContactCertificates
import all CroppedDiagonalGapBudget
import all Erdos556External.Even47DetourIncidence
import all Erdos556External.ShortOutsidePath
import Lean

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell11 : Certificate :=
  .split 41 (.split 35 (.split 32 (.cover [[0, 1, 15, 29, 43], [2, 16, 30], [5, 6], [7, 8, 23], [9, 10, 25, 33], [11], [14, 22], [21, 37], [24, 38]]) (.cover [[0, 1, 15, 29, 43], [2, 3, 17, 31], [4, 5], [6, 7, 14, 22], [8, 9, 16, 24], [10, 18, 25, 33], [11, 39], [21, 37], [23, 38], [30]])) (.split 34 (.cover [[0, 1, 15, 29, 43], [2, 3, 17, 31], [4, 5], [6, 7, 14, 22], [8, 9, 16, 24], [11, 25, 39], [20, 21, 28, 36], [23, 37, 38], [30], [32]]) (.cover [[0, 1, 15, 29, 43], [2, 3, 17, 31], [4, 5, 19], [6, 7, 14, 22], [8, 9, 16, 24], [10, 18, 25, 33], [11, 39], [20, 21, 28, 36], [23, 37, 38], [30], [32]]))) (.split 34 (.cover [[0, 1, 15, 29, 43], [2, 3, 17, 31], [4, 5, 12], [6, 7, 14, 22], [8, 9, 16, 24], [11, 25, 39, 40], [13, 28, 42], [20, 21, 36], [23, 37, 38], [30], [32]]) (.split 32 (.split 42 (.cover [[1, 2, 16, 30], [5, 6, 20], [7, 8, 15, 23], [9, 10, 25, 33], [11, 12, 26], [19, 35], [21, 29, 36, 37], [22], [24, 38]]) (.cover [[0, 1, 15, 29, 43], [2, 16, 30], [5, 6, 13], [7, 8, 23], [9, 10, 25, 33], [11, 12, 26], [14, 22], [19, 20, 27, 35], [21, 28, 36], [24, 38], [37]])) (.cover [[0, 1, 15, 29, 43], [2, 3, 17, 31], [4, 5, 12], [6, 7, 14, 22], [8, 9, 16, 24], [10, 18, 25, 26, 33], [11, 39, 40], [13, 27, 28, 42], [19, 20, 35], [21, 36, 37], [23, 38], [30]])))

theorem ready11 : verify 11 12 (List.range 44) cell11=true :=
  by decide +kernel

theorem bound11 (S : Finset Nat) (subset : ∀ a∈S,a<44) (independent : Independent 11 S) :
    S.card≤12 :=
  sound ready11 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

#print axioms bound11
end Erdos556External.C32ContactCertificates


namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell12 : Certificate :=
  .split 44 (.split 47 (.split 38 (.split 33 (.cover [[0, 15], [4, 5], [6, 7, 22], [8, 9, 26], [10, 19, 27, 36], [12], [23, 40], [24, 25]]) (.cover [[0, 15], [3, 4, 12], [5, 6], [7, 8, 23], [9, 10, 18, 27, 36], [19, 34], [22, 40], [24, 25], [26, 41, 42]])) (.cover [[0, 15, 30], [3, 4, 12], [5, 6, 21], [7, 8, 23], [9, 10, 18, 27, 36], [11, 19, 20, 37], [22, 39, 40], [24, 25], [26, 41, 42], [33, 34]])) (.split 38 (.split 34 (.cover [[0, 1, 16, 31, 46], [2, 17, 32], [5, 6], [7, 8, 23], [9, 10, 27, 36], [12], [15, 24], [22, 40], [25, 26, 41]]) (.cover [[0, 1, 16, 31, 46], [2, 3, 18, 33], [4, 5], [6, 7, 15, 24], [8, 9, 17, 26], [10, 19, 27, 36], [12, 42], [22, 23, 40], [25, 41], [32]])) (.split 36 (.cover [[0, 1, 16, 31, 46], [2, 3, 33], [4, 5, 20], [6, 7, 15, 24], [8, 17, 25, 26], [11], [12, 42], [21, 22, 30, 39], [23, 32, 40, 41], [34]]) (.cover [[0, 1, 16, 31, 46], [2, 3, 18, 33], [4, 5, 20], [6, 7, 15, 24], [8, 9, 17, 26], [10, 11, 19, 37], [12, 27, 42], [21, 22, 30, 39], [23, 32, 40, 41], [25], [34]])))) (.split 39 (.split 47 (.cover [[0, 15, 45], [3, 4, 12], [5, 6, 14], [7, 8, 23], [9, 10, 18, 27, 36], [11, 19, 20, 28, 37], [13, 29], [25, 26, 41], [33, 34, 42], [35, 43]]) (.split 36 (.cover [[0, 1, 16, 46], [2, 3, 33], [4, 5, 13], [6, 7, 15], [8, 17, 25, 26], [11, 20, 29], [12, 42, 43], [14, 45], [23, 32, 41], [34, 35]]) (.split 34 (.cover [[0, 1, 16, 46], [2, 17, 32], [5, 6, 14], [7, 8, 23], [9, 10, 27], [11, 20, 28, 29, 37], [12, 13], [15, 45], [25, 26, 41]]) (.cover [[0, 1, 16, 46], [2, 3, 18, 33], [4, 5, 13], [6, 7, 15], [8, 9, 17, 26], [10, 11, 19, 28, 37], [12, 27, 42, 43], [14, 29, 45], [20, 35], [23, 32, 41], [25]])))) (.split 36 (.split 47 (.split 35 (.split 33 (.split 26 (.split 24 (.cover [[0, 30, 45], [11, 29, 38], [12, 13], [14], [21, 22], [23]]) (.cover [[0, 15, 30, 45], [6, 7, 22], [11, 29, 38], [12, 13], [14], [21], [23, 40]])) (.cover [[0, 15, 30, 45], [6, 7, 22], [8, 23], [11, 29, 38], [12, 13], [14], [21], [24, 25, 40]])) (.cover [[0, 15, 30, 45], [3, 12], [6, 7, 22], [8, 23], [11, 29, 38], [13, 14], [21], [24, 25, 40], [26, 41, 42]])) (.cover [[0, 15, 30, 45], [3, 4, 12], [5, 6, 14], [7, 8, 23], [11, 20, 29, 38], [13, 43], [21, 22], [24, 25, 40], [26, 41, 42], [33, 34]])) (.cover [[0, 1, 16, 31, 46], [2, 3, 33], [4, 5, 13], [6, 7, 15, 24], [8, 17, 25, 26], [11, 20, 29, 38], [12, 42, 43], [14, 30, 45], [21, 22], [23, 32, 40, 41], [34, 35]])) (.split 35 (.split 47 (.split 42 (.cover [[0, 15, 30, 45], [3, 18], [6, 7, 22], [8, 9], [10, 11, 28, 37], [13, 14, 29], [21, 38], [23, 40], [24, 25]]) (.split 33 (.split 27 (.cover [[0, 15, 30, 45], [6, 7, 22], [8, 23], [11, 29, 37, 38], [13, 14], [21], [24, 25, 40]]) (.cover [[0, 15, 30, 45], [6, 7, 22], [8, 9, 26], [10, 11, 28, 37], [12, 13], [14, 29], [21, 38], [23, 40], [24, 25]])) (.cover [[0, 15, 30, 45], [3, 12], [6, 7, 22], [8, 9, 26], [10, 11, 28, 37], [13, 14, 29], [18, 27], [21, 38], [23, 40, 41], [24, 25]]))) (.split 38 (.split 42 (.split 45 (.cover [[1, 2, 17, 32], [3, 18], [6, 7, 22], [8, 9], [10, 28], [13], [16, 24, 25], [23, 31, 40]]) (.cover [[0, 1, 16, 31, 46], [2, 3, 18], [6, 7, 15, 24], [8, 9, 17], [10, 28], [13, 14], [22, 23, 40], [25], [32]])) (.cover [[0, 1, 16, 31, 46], [2, 3, 18, 33], [6, 7, 15, 24], [8, 9, 17, 26], [10, 27, 28], [12, 13], [14, 45], [22, 23, 40], [25, 41], [32]])) (.cover [[0, 1, 16, 31, 46], [2, 3, 18, 33], [6, 7, 15, 24], [8, 9, 17, 26], [10, 11, 28, 37], [12, 13], [14, 29, 30, 45], [21, 22], [23, 32, 40, 41], [25], [27, 42]]))) (.split 34 (.split 45 (.cover [[1, 2, 17, 32, 47], [5, 6, 21], [7, 8, 16, 25], [9, 10, 27], [11, 20, 28, 37], [12, 13], [22, 23, 31, 40], [24], [26, 41], [38]]) (.split 40 (.cover [[0, 1, 16, 46], [2, 17, 47], [5, 6, 14], [7, 8], [9, 10, 27], [11, 20, 28, 29, 37], [12, 13], [15, 30], [21, 38], [26]]) (.cover [[0, 1, 16, 31, 46], [2, 17, 32, 47], [5, 6, 14], [7, 8, 23], [9, 10, 27], [11, 20, 28, 29, 37], [12, 13], [15, 24], [21, 22, 30], [25, 26, 41], [38]]))) (.cover [[0, 1, 16, 31, 46], [2, 3, 18, 33], [4, 5, 13], [6, 7, 15, 24], [8, 9, 17, 26], [10, 11, 19, 28, 37], [12, 27, 42, 43], [14, 29, 30, 45], [20, 21, 38], [22, 23, 40], [25, 41], [32, 47]])))))

theorem ready12 : verify 12 12 (List.range 48) cell12=true :=
  by decide +kernel

theorem bound12 (S : Finset Nat) (subset : ∀ a∈S,a<48) (independent : Independent 12 S) :
    S.card≤12 :=
  sound ready12 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

#print axioms bound12
end Erdos556External.C32ContactCertificates


namespace Erdos556External.C16FourContactBound

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C32ContactCertificates
open scoped BigOperators
set_option autoImplicit false
universe u

macro "c16CroppedSplice%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CroppedDiagonalGapBudget
    `Erdos556External.CroppedDiagonalGapBudget.splice))

private def reversePath {V : Type u} {q : Nat} (G : SimpleGraph V)
    (Q : Path G.Adj (q+1)) : Path G.Adj (q+1) where
  vertex i := Q.vertex ⟨q-i.val,by omega⟩
  injective := by
    intro i j same
    have values := congrArg Fin.val (Q.injective same)
    apply Fin.ext
    have hb := j.isLt
    have ha := i.isLt
    change q-i.val=q-j.val at values
    omega
  step i := by
    have bound := i.isLt
    have edge := (Q.step ⟨q-i.val-1,by omega⟩).symm
    change G.Adj (Q.vertex ⟨q-i.val,_⟩) (Q.vertex ⟨q-(i.val+1),_⟩)
    convert edge using 2 <;> (apply Fin.ext; simp; omega)

theorem from_independence {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P) (long : 9≤q)
    (capacity : ∀ S : Finset Nat, (∀ v∈S,v<4*(p+1)) →
      Independent (p+1) S → S.card≤12) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤12 := by
  classical
  let row (r : Fin 4) : Fin (q+1) := ⟨3*r.val,by have := r.isLt;omega⟩
  let C := {x : Fin 4×Fin (p+1) // G.Adj (Q.vertex (row x.1)) (P.vertex x.2)}
  let code (x : C) := x.val.1.val*(p+1)+x.val.2.val
  have col (x : C) : code x%(p+1)=x.val.2.val := by
    simp [code,Nat.mod_eq_of_lt x.val.2.isLt]
  have level (x : C) : code x/(p+1)=x.val.1.val := by
    change (x.val.1.val*(p+1)+x.val.2.val)/(p+1)=x.val.1.val
    rw [Nat.mul_comm x.val.1.val,Nat.mul_add_div (by omega : 0<p+1),
      Nat.div_eq_of_lt x.val.2.isLt, Nat.add_zero]
  have code_once : Function.Injective code := by
    intro x y same
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simpa only [level] using congrArg (fun n=>n/(p+1)) same
    simpa only [col] using congrArg (fun n=>n%(p+1)) same
  have code_bound (x : C) : code x<4*(p+1) := by
    have first : x.val.1.val+1≤4 := x.val.1.isLt
    have room := Nat.mul_le_mul_right (p+1) first
    rw [Nat.add_mul,Nat.one_mul] at room
    have limit := x.val.2.isLt
    dsimp [code]
    omega
  have impossible (x y : C) (before : x.val.2.val<y.val.2.val)
      (hit : clash (p+1) (code x) (code y)=true) : False := by
    unfold clash at hit
    simp only [col,level] at hit
    have payment : distance x.val.2.val y.val.2.val=3*distance x.val.1.val y.val.1.val ∨
        distance x.val.2.val y.val.2.val=3*distance x.val.1.val y.val.1.val+1 :=
      of_decide_eq_true hit
    by_cases ordered : x.val.1.val≤y.val.1.val
    · exact absent (c16CroppedSplice% G P Q apart before
        (show (row x.val.1).val≤(row y.val.1).val by dsimp [row];omega)
        (by dsimp [row];unfold distance at payment;omega)
        (by dsimp [row];unfold distance at payment;omega) x.property.symm y.property.symm)
    let R := reversePath G Q
    let rev (a : Fin 4) : Fin (q+1) := ⟨q-(row a).val,by omega⟩
    have fresh (i j) : P.vertex i≠R.vertex j := apart i _
    have atRev (a : Fin 4) : R.vertex (rev a)=Q.vertex (row a) := by
      dsimp [R,reversePath,rev]
      congr 1
      apply Fin.ext
      change q-(q-(row a).val)=(row a).val
      have h := (row a).isLt
      omega
    exact absent (c16CroppedSplice% G P R fresh before
      (show (rev x.val.1).val≤(rev y.val.1).val by dsimp [rev,row];omega)
      (by dsimp [rev,row];unfold distance at payment;omega)
      (by dsimp [rev,row];unfold distance at payment;omega)
      (by rw [atRev];exact x.property.symm) (by rw [atRev];exact y.property.symm))
  let S := (Finset.univ : Finset C).image code
  have independent : Independent (p+1) S := by
    intro a inA b inB hit
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp inA
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp inB
    rcases lt_trichotomy x.val.2.val y.val.2.val with before|columns|after
    · exact (impossible x y before hit).elim
    · unfold clash at hit
      simp only [col,level,columns] at hit
      have eq := of_decide_eq_true hit
      have rows : x.val.1.val=y.val.1.val := by unfold distance at eq;omega
      apply congrArg code
      exact Subtype.ext (Prod.ext (Fin.ext rows) (Fin.ext columns))
    have reverse : clash (p+1) (code y) (code x)=true := by
      unfold clash distance at *
      simpa only [Nat.add_comm] using hit
    exact (impossible y x after reverse).elim
  have count := capacity S (by intro a ha;obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha;exact code_bound x) independent
  have support : S.card=Fintype.card C := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ code_once,Finset.card_univ]
  rw [support] at count
  let split : C ≃ (Σ r : Fin 4,{i : Fin (p+1) // G.Adj (Q.vertex (row r)) (P.vertex i)}) :=
    ⟨fun x=>⟨x.val.1,⟨x.val.2,x.property⟩⟩,fun x=>⟨(x.1,x.2.val),x.2.property⟩,
      by rintro ⟨⟨a,b⟩,h⟩;rfl,by rintro ⟨a,b,h⟩;rfl⟩
  rw [Fintype.card_congr split,Fintype.card_sigma] at count
  exact count

theorem selected {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (wide : 9≤q) (low : 10≤p) (roof : p≤11) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤12 := by
  apply from_independence G P Q apart absent wide
  have split : p=10 ∨ p=11 := by omega
  rcases split with rfl|rfl
  · exact bound11
  exact bound12

#print axioms selected

end Erdos556External.C16FourContactBound


/-! Christian Hissibini, private. Reduction to nine edges using the four-contact bound and reciprocal internal neighbor bounds. -/

namespace Erdos556External.C16ShortenNine
open Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

macro "c16OutsidePathFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsidePath name.getId))

theorem shorten_nine {V : Type u} [Fintype V] {edge : V → V → Prop}
    {p q δ : Nat} (symmetric : ∀ {x y},edge x y → edge y x)
    (loopless : ∀ x,¬edge x x)
    (degree : ∀ x,δ ≤ Fintype.card {y // edge x y})
    (margin : Fintype.card V+1 ≤ 4*δ) (pLong : 10≤p) (roof : p≤11)
    (P : Path edge (p+1)) (Q : Path edge (q+1)) (long : 3 ≤ q)
    (apart : ∀ i j,P.vertex i ≠ Q.vertex j)
    (noExtension : ¬PathExtension.Extends P) :
    ∃ r,3 ≤ r ∧ r ≤ 9 ∧ ∃ R : Path edge (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀ i j,P.vertex i ≠ R.vertex j := by
  classical
  let onP : V → Prop := fun v => ∃ i,P.vertex i=v
  let allowed : V → Prop := fun v => ¬onP v
  have inhabit : ∃ k,(c16OutsidePathFact% Erdos556External.ShortOutsidePath.Eligible) edge allowed (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) k := by
    refine ⟨q,long,Q,rfl,rfl,?_⟩
    intro j ⟨i,same⟩
    exact apart i j same
  obtain ⟨k,⟨lower,T,first,last,inside⟩,minimum⟩ := (c16OutsidePathFact% Erdos556External.ShortOutsidePath.recruit_minimum) inhabit
  refine ⟨k,lower,?_,T,first,last,?_⟩
  · by_contra tooLong
    have wide : 10 ≤ k := by omega
    let pick : Fin 4 → Fin (k+1) := fun a => ⟨3*a.val,by have := a.isLt;omega⟩
    have pick_inj : Function.Injective pick := by
      intro a b same
      have values := congrArg Fin.val same
      change 3*a.val=3*b.val at values
      exact Fin.ext (by omega)
    let onT : V → Prop := fun v => ∃ j,T.vertex j=v
    have noP : ∀ i j,P.vertex i ≠ T.vertex j := by
      intro i j same
      exact inside j ⟨i,same⟩
    let T0 : Path edge 10 := T.window (D:=9) ⟨0,by omega⟩
    have zeroAt : ∀ j : Fin 10,T0.vertex j=T.vertex ⟨j.val,by omega⟩ := by
      intro j
      simp only [T0,Path.window,Nat.zero_add]
    have apart0 : ∀ i j,P.vertex i ≠ T0.vertex j := by
      intro i j
      rw [zeroAt]
      exact noP i _
    let G : SimpleGraph V := ⟨edge,⟨fun _ _ h=>symmetric h⟩,⟨loopless⟩⟩
    let rows (a : Fin 4) : Fin (9+1) := ⟨3*a.val,by have h:=a.isLt;omega⟩
    have contacts := C16FourContactBound.selected G (q:=9) P T0 apart0 noExtension (by decide) pLong roof
    change (∑ a : Fin 4,PathDoubleSweep.contacts P (T0.vertex (rows a)))≤12 at contacts
    have internal : ∀ a : Fin 4,
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick a)) (T.vertex j)} ≤ 4 := by
      intro a
      exact (c16OutsidePathFact% Erdos556External.ShortOutsidePath.internal_neighbor_bound) wide (fun {a b : V} (h : edge a b) => symmetric h)
        loopless T first last inside minimum (pick a)
    have internalMiddle (a : Fin 4) (middle : a=1 ∨ a=2) :
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick a)) (T.vertex j)} ≤ 2 := by
      let i := pick a
      have iLower : 3 ≤ i.val := by
        rcases middle with rfl|rfl
        · change 3≤3; decide
        · change 3≤6; decide
      have iUpper : i.val+2≤k := by
        rcases middle with rfl|rfl
        · change 3+2≤k; omega
        · change 6+2≤k; omega
      let A := {j : Fin (k+1) // edge (T.vertex i) (T.vertex j)}
      have adjacent (x : A) : x.val.val+1=i.val ∨ i.val+1=x.val.val := by
        have f := (c16OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum i x.val x.property
        have r := (c16OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum x.val i (symmetric x.property)
        omega
      let label (x : A) : Fin 2 := if x.val.val+1=i.val then 0 else 1
      have inj : Function.Injective label := by
        intro x y same
        apply Subtype.ext
        apply Fin.ext
        have hx := adjacent x
        have hy := adjacent y
        by_cases px : x.val.val+1=i.val <;> by_cases py : y.val.val+1=i.val
        · omega
        · simp [label,px,py] at same
        · simp [label,px,py] at same
        · omega
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective label inj
    have firstTighter :
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick 0)) (T.vertex j)} ≤ 3 := by
      let A := {j : Fin (k+1) // edge (T.vertex (pick 0)) (T.vertex j)}
      have options (j : A) : j.val.val=1 ∨ j.val.val=k-1 ∨ j.val.val=k := by
        have allowed := (c16OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum
          (pick 0) j.val j.property
        have upper := j.val.isLt
        change j.val.val+1=0 ∨ 0+1=j.val.val ∨ 0≤1 ∧ k-1≤j.val.val ∨ 1<0 ∧ j.val.val≤1 at allowed
        omega
      let label (j : A) : Fin 3 := if j.val.val=1 then 0 else if j.val.val=k-1 then 1 else 2
      have injective : Function.Injective label := by
        intro i j same
        apply Subtype.ext
        apply Fin.ext
        have notOne : k≠1 := by omega
        have notTwo : k-1≠1 := by omega
        have notSelf : k≠k-1 := by omega
        rcases options i with a|a|a <;> rcases options j with b|b|b <;> simp_all [label] <;> omega
      exact (Fintype.card_le_of_injective label injective).trans_eq (Fintype.card_fin _)
    have lastTighter (exactLength : k=10) :
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick 3)) (T.vertex j)} ≤ 3 := by
      have noChord : ¬edge (T.vertex ⟨1,by omega⟩) (T.vertex ⟨9,by omega⟩) := by
        intro chord
        let physical : List V :=
          [T.vertex ⟨0,by omega⟩,T.vertex ⟨1,by omega⟩,T.vertex ⟨9,by omega⟩,T.vertex ⟨k,by omega⟩]
        have vertexNe {i j : Fin (k+1)} (different : i.val≠j.val) : T.vertex i≠T.vertex j :=
          fun same=>different (congrArg Fin.val (T.injective same))
        have distinct : physical.Nodup := by
          simp only [physical,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨⟨vertexNe (by change 0≠1; decide),vertexNe (by change 0≠9; decide),vertexNe (by change 0≠k; omega)⟩,
            ⟨⟨vertexNe (by change 1≠9; decide),vertexNe (by change 1≠k; omega)⟩,⟨vertexNe (by change 9≠k; omega),by simp⟩⟩⟩
        have edge₀ : edge (T.vertex ⟨0,by omega⟩) (T.vertex ⟨1,by omega⟩) :=
          T.step ⟨0,by omega⟩
        have edge₉ : edge (T.vertex ⟨9,by omega⟩) (T.vertex ⟨k,by omega⟩) := by
          have lastIndex : (⟨10,by omega⟩ : Fin (k+1))=⟨k,by omega⟩ := Fin.ext exactLength.symm
          rw [←lastIndex]
          exact T.step ⟨9,by omega⟩
        have chain : Erdos556Splices.Chain edge physical := .cons edge₀ (.cons chord (.cons edge₉ (.single _)))
        let R : Path edge 4 := Erdos556.IndexedPaths.ofList physical ⟨distinct,chain⟩ rfl
        apply minimum 3 (by omega)
        refine ⟨by omega,R,first,last,?_⟩
        intro i
        have mem : R.vertex i∈physical := List.getElem_mem _
        simp only [physical,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with same|same|same|same <;> rw [same] <;> exact inside _
      let A := {j : Fin (k+1) // edge (T.vertex (pick 3)) (T.vertex j)}
      have options (j : A) : j.val.val=0 ∨ j.val.val=8 ∨ j.val.val=10 := by
        have band := (c16OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum
          (pick 3) j.val j.property
        have upper := j.val.isLt
        have missingOne : j.val.val≠1 := by
          intro same
          have atOne : j.val=⟨1,by omega⟩ := Fin.ext same
          have actual : edge (T.vertex (pick 3)) (T.vertex ⟨1,by omega⟩) := by rw [←atOne]; exact j.property
          exact noChord (symmetric actual)
        change j.val.val+1=9 ∨ 9+1=j.val.val ∨ 9≤1 ∧ k-1≤j.val.val ∨ 1<9 ∧ j.val.val≤1 at band
        omega
      let code (j : A) : Nat := if j.val.val=0 then 0 else if j.val.val=8 then 1 else 2
      let label (j : A) : Fin 3 := ⟨code j,by unfold code;split_ifs <;> decide⟩
      have injective : Function.Injective label := by
        intro i j same
        apply Subtype.ext
        apply Fin.ext
        let decode (a : Nat) : Nat := if a=0 then 0 else if a=1 then 8 else 10
        have recovered (a : A) : decode (code a)=a.val.val := by
          change decode (if a.val.val=0 then 0 else if a.val.val=8 then 1 else 2)=a.val.val
          rcases options a with eq|eq|eq <;> rw [eq] <;> simp [decode]
        exact (recovered i).symm.trans ((congrArg decode (congrArg Fin.val same)).trans (recovered j))
      exact (Fintype.card_le_of_injective label injective).trans_eq (Fintype.card_fin _)
    have common : ∃ a b : Fin 4,∃ z : V,a ≠ b ∧ ¬onP z ∧ ¬onT z ∧
        edge (T.vertex (pick a)) z ∧ edge (T.vertex (pick b)) z := by
      by_contra absent
      let C := {av : Fin 4 × V // edge (T.vertex (pick av.1)) av.2}
      let CP := {x : C // onP x.val.2}
      let CT := {x : C // onT x.val.2}
      let CR := {x : C // ¬onP x.val.2 ∧ ¬onT x.val.2}
      have sameAnchor : ∀ a b z,¬onP z → ¬onT z →
          edge (T.vertex (pick a)) z → edge (T.vertex (pick b)) z → a=b := by
        intro a b z hp ht ea eb
        by_contra different
        exact absent ⟨a,b,z,different,hp,ht,ea,eb⟩
      have totalLower : 4*δ ≤ Fintype.card C := by
        let chooseNeighbor : Fin 4 × Fin δ → C := fun av =>
          let n := (Fintype.equivFin {v : V // edge (T.vertex (pick av.1)) v}).symm
            ⟨av.2.val,Nat.lt_of_lt_of_le av.2.isLt (degree _)⟩
          ⟨(av.1,n.val),n.property⟩
        have inj : Function.Injective chooseNeighbor := by
          intro av bv same
          have bases := congrArg (fun x : C => x.val.1) same
          have vertices := congrArg (fun x : C => x.val.2) same
          rcases av with ⟨a,v⟩
          rcases bv with ⟨b,w⟩
          change a=b at bases
          subst b
          apply Prod.ext
          · rfl
          · apply Fin.ext
            have neighborSame := Subtype.ext vertices
            have indices := (Fintype.equivFin {z : V // edge (T.vertex (pick a)) z}).symm.injective neighborSame
            have values := congrArg (fun t : Fin (Fintype.card {z : V // edge (T.vertex (pick a)) z}) => t.val) indices
            change v.val=w.val at values
            exact values
        simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective chooseNeighbor inj
      have pBound : Fintype.card CP≤12 := by
        let E := Σ a : Fin 4,{j : Fin (p+1) // edge (T0.vertex (rows a)) (P.vertex j)}
        let f : CP → E := fun x =>
          ⟨x.val.val.1,⟨Classical.choose x.property,by
            rw [Classical.choose_spec x.property,zeroAt]
            exact x.val.property⟩⟩
        have inj : Function.Injective f := by
          intro x y same
          have row := congrArg Sigma.fst same
          have ind := congrArg (fun t : E=>t.2.val) same
          apply Subtype.ext
          apply Subtype.ext
          exact Prod.ext row ((Classical.choose_spec x.property).symm.trans
            ((congrArg P.vertex ind).trans (Classical.choose_spec y.property)))
        have counted := Fintype.card_le_of_injective f inj
        dsimp only [E] at counted
        rw [Fintype.card_sigma] at counted
        change Fintype.card CP≤∑ a : Fin 4,PathDoubleSweep.contacts P (T0.vertex (rows a)) at counted
        omega
      have tBound : Fintype.card CT ≤ (if k=10 then 10 else 11) := by
        let neighbor (a : Fin 4) := {j : Fin (k+1) // edge (T.vertex (pick a)) (T.vertex j)}
        let index (x : CT) : neighbor x.val.val.1 :=
          ⟨Classical.choose x.property,by rw [Classical.choose_spec x.property];exact x.val.property⟩
        let f : CT → Fin 4 × Fin 4 := fun x =>
          (x.val.val.1,⟨(Fintype.equivFin (neighbor x.val.val.1) (index x)).val,
            Nat.lt_of_lt_of_le (Fintype.equivFin (neighbor x.val.val.1) (index x)).isLt (internal _)⟩)
        have inj : Function.Injective f := by
          intro x y same
          have anchor := congrArg Prod.fst same
          have code := congrArg (fun z : Fin 4 × Fin 4 => z.2.val) same
          rcases x with ⟨⟨⟨a,x⟩,ex⟩,hx⟩
          rcases y with ⟨⟨⟨b,y⟩,ey⟩,hy⟩
          change a=b at anchor
          subst b
          have recovered : (Classical.choose hx : Fin (k+1))=Classical.choose hy := by
            have actual := (Fintype.equivFin (neighbor a)).injective (Fin.ext code)
            exact congrArg Subtype.val actual
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun v => (a,v)) ((Classical.choose_spec hx).symm.trans
            ((congrArg T.vertex recovered).trans (Classical.choose_spec hy)))
        let Allowed := {z : Fin 4 × Fin 4 // ((z.1=1 ∨ z.1=2) → z.2.val<2) ∧
          (z.1=0 → z.2.val<3) ∧ (k=10 ∧ z.1=3 → z.2.val<3)}
        let narrow (x : CT) : Allowed := ⟨f x,by
          constructor
          · intro indexEq
            change (x.val.val.1=1 ∨ x.val.val.1=2) at indexEq
            change (Fintype.equivFin (neighbor x.val.val.1) (index x)).val<2
            have bound := (Fintype.equivFin (neighbor x.val.val.1) (index x)).isLt
            exact bound.trans_le (internalMiddle x.val.val.1 indexEq)
          refine ⟨?_,?_⟩
          · intro firstIndex
            change x.val.val.1=0 at firstIndex
            change (Fintype.equivFin (neighbor x.val.val.1) (index x)).val<3
            have bound := (Fintype.equivFin (neighbor x.val.val.1) (index x)).isLt
            have firstBound := firstTighter
            change Fintype.card (neighbor 0)≤3 at firstBound
            exact bound.trans_le (firstIndex.symm ▸ firstBound)
          rintro ⟨exactLength,lastIndex⟩
          change x.val.val.1=3 at lastIndex
          change (Fintype.equivFin (neighbor x.val.val.1) (index x)).val<3
          have bound := (Fintype.equivFin (neighbor x.val.val.1) (index x)).isLt
          have lastBound := lastTighter exactLength
          change Fintype.card (neighbor 3)≤3 at lastBound
          exact bound.trans_le (lastIndex.symm ▸ lastBound)⟩
        have narrowInj : Function.Injective narrow := fun _ _ same=>inj (congrArg Subtype.val same)
        have size : Fintype.card Allowed=(if k=10 then 10 else 11) := by
          by_cases h : k=10
          · simp only [Allowed,h,if_pos, true_and]
            decide +kernel
          simp only [Allowed,h,if_neg,false_and,IsEmpty.forall_iff,true_and,and_true]
          decide +kernel
        exact (Fintype.card_le_of_injective narrow narrowInj).trans_eq size
      have outsideBound : Fintype.card CR+(p+1)+(k+1) ≤ Fintype.card V := by
        let f : Sum CR (Sum (Fin (p+1)) (Fin (k+1))) → V :=
          Sum.elim (fun x => x.val.val.2) (Sum.elim P.vertex T.vertex)
        have inj : Function.Injective f := by
          intro x y same
          rcases x with x | (i | j) <;> rcases y with y | (h | l)
          · apply congrArg Sum.inl
            apply Subtype.ext
            apply Subtype.ext
            apply Prod.ext
            · apply sameAnchor _ _ x.val.val.2 x.property.1 x.property.2 x.val.property
              have vertexSame : x.val.val.2=y.val.val.2 := same
              exact vertexSame.symm ▸ y.val.property
            · exact same
          · exact False.elim (x.property.1 ⟨h,same.symm⟩)
          · exact False.elim (x.property.2 ⟨l,same.symm⟩)
          · exact False.elim (y.property.1 ⟨i,same⟩)
          · exact congrArg (fun z => Sum.inr (Sum.inl z)) (P.injective same)
          · exact False.elim (noP i l same)
          · exact False.elim (y.property.2 ⟨j,same⟩)
          · exact False.elim (noP h j same.symm)
          · exact congrArg (fun z => Sum.inr (Sum.inr z)) (T.injective same)
        have count := Fintype.card_le_of_injective f inj
        simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_assoc] using count
      have partition := (c16OutsidePathFact% Erdos556External.ShortOutsidePath.cover_card) (fun x : C => onP x.val.2) (fun x => onT x.val.2)
        (fun x => ¬onP x.val.2 ∧ ¬onT x.val.2) (by
          intro x;by_cases hp : onP x.val.2;exact Or.inl hp
          by_cases ht : onT x.val.2;exact Or.inr (Or.inl ht)
          exact Or.inr (Or.inr ⟨hp,ht⟩))
      change Fintype.card C ≤ Fintype.card CP+Fintype.card CT+Fintype.card CR at partition
      by_cases exactLength : k=10
      · simp [exactLength] at tBound
        omega
      simp [exactLength] at tBound
      omega
    obtain ⟨a,b,z,different,offP,offT,ea,eb⟩ := common
    have avoidT : ∀ j,T.vertex j ≠ z := by intro j same;exact offT ⟨j,same⟩
    have detour : ∃ r,3 ≤ r ∧ r < k ∧ ∃ R : Path edge (r+1),
        R.vertex ⟨0,by omega⟩=T.vertex ⟨0,by omega⟩ ∧
        R.vertex ⟨r,by omega⟩=T.vertex ⟨k,by omega⟩ ∧
        ∀ t,(∃ j,R.vertex t=T.vertex j) ∨ R.vertex t=z := by
      have ai := a.isLt
      have bi := b.isLt
      have values : a.val ≠ b.val := fun same => different (Fin.ext same)
      by_cases order : a.val < b.val
      · obtain ⟨r,_,lo,sh,R,st,fi,sup⟩ := PathSegmentSplice.fresh_shortcut T (pick a) (pick b)
          (by dsimp [pick];omega) (by dsimp [pick];omega) z avoidT ea (symmetric eb)
        exact ⟨r,lo,sh,R,st,fi,sup⟩
      · obtain ⟨r,_,lo,sh,R,st,fi,sup⟩ := PathSegmentSplice.fresh_shortcut T (pick b) (pick a)
          (by dsimp [pick];omega) (by dsimp [pick];omega) z avoidT eb (symmetric ea)
        exact ⟨r,lo,sh,R,st,fi,sup⟩
    obtain ⟨r,lo,sh,R,st,fi,support⟩ := detour
    apply minimum r sh
    refine ⟨lo,R,st.trans first,fi.trans last,?_⟩
    intro t
    rcases support t with ⟨j,same⟩ | atZ
    · rw [same];exact inside j
    · rw [atZ];exact offP
  · intro i j same
    exact inside j ⟨i,same⟩

#print axioms shorten_nine

end Erdos556External.C16ShortenNine
