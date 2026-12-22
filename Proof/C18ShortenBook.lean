module
public meta import Lean.PrivateName
import all C32ContactCertificates
import all C20FourContact
import all Erdos556External.Even47DetourIncidence
import all Erdos556External.ShortOutsidePath
import Lean
import all Erdos556External.ShortOutsideEight
import all Erdos556External.BicycleLengthBound

namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell13 : Certificate :=
  .split 50 (.split 40 (.split 38 (.cover [[0, 16, 32], [3, 4, 13], [7, 8, 24], [9, 19, 28, 29], [12, 42], [14, 15], [23, 43], [25, 35, 44, 45], [26, 27], [36, 46]]) (.cover [[0, 16, 32, 48], [3, 4, 13], [5, 6, 15], [7, 8, 24], [9, 19, 28, 29], [12, 22, 42], [14, 46, 47], [23, 43], [25, 35, 44, 45], [26, 27], [36, 37]])) (.split 38 (.split 46 (.cover [[0, 16, 32], [3, 4, 20], [7, 8, 24], [9, 10, 19, 39], [11, 12, 31, 41], [15], [23, 42, 43], [25, 35, 44], [26, 27], [28]]) (.split 36 (.cover [[0, 16, 32], [7, 8, 24], [9, 10, 29, 39], [11, 12, 31, 41], [13, 14, 30], [15], [23, 42, 43], [25, 44], [26, 27], [28]]) (.cover [[0, 16, 32], [3, 4, 13], [7, 8, 24], [9, 10, 19, 29, 39], [11, 12, 31, 41], [14, 15], [20, 30], [23, 42, 43], [25, 35, 44, 45], [26, 27], [28]]))) (.cover [[0, 16, 32, 48], [3, 4, 13], [5, 6, 15], [7, 8, 24], [9, 10, 19, 29, 39], [11, 12, 21, 31, 41], [14, 30, 46, 47], [20, 36, 37], [22, 23, 42], [25, 35, 44, 45], [26, 27, 43], [28]]))) (.split 42 (.split 39 (.cover [[0, 1, 17, 49], [2, 3, 35, 51], [4, 5, 14], [6, 7, 16], [8, 18, 27, 28], [11, 21, 31], [13, 45, 46], [15, 47, 48], [24, 25, 34, 44], [36, 37], [38]]) (.cover [[0, 1, 17, 49], [2, 3, 19, 35, 51], [4, 5, 14], [6, 7, 16], [8, 9, 18, 28], [10, 11, 20, 30, 40], [13, 29, 45, 46], [15, 31, 47, 48], [21, 37, 38], [24, 25, 34, 44], [27], [36]])) (.split 39 (.split 43 (.split 47 (.cover [[0, 1, 17, 49], [2, 3, 35, 51], [4, 5, 21], [6, 7, 16], [8, 18, 28], [11, 12, 41], [13, 45], [22, 32], [25], [36]]) (.cover [[0, 1, 17, 49], [2, 3, 35, 51], [4, 5, 14], [6, 7, 16], [8, 18, 28], [11, 12, 21, 31, 41], [13, 45, 46], [15, 32, 48], [22, 38], [25], [36, 37]])) (.cover [[0, 1, 17, 33, 49], [2, 3, 35, 51], [4, 5, 14], [6, 7, 16, 26], [8, 18, 27, 28], [11, 12, 21, 31, 41], [13, 45, 46], [15, 32, 48], [22, 23], [24, 25, 34, 44], [36, 37], [38, 47]])) (.split 47 (.cover [[0, 1, 17, 33, 49], [2, 3, 19, 35, 51], [4, 5, 21], [6, 7, 16, 26], [8, 9, 18, 28], [10, 11, 20, 40], [12, 22, 32, 41], [13, 29, 45], [23, 24, 43], [25, 34, 44], [27], [36]]) (.split 38 (.split 46 (.split 40 (.cover [[0, 1, 17, 33, 49], [2, 3, 19, 35, 51], [4], [7, 8, 24], [9, 18, 28], [12, 32], [15, 16], [23, 43], [25, 34, 44], [26, 27]]) (.cover [[0, 1, 17, 33, 49], [2, 3, 19, 35, 51], [4, 20], [7, 8, 24], [9, 10], [11, 12, 31, 41], [15, 16, 32], [18, 27, 28], [23, 43], [25, 34, 44], [26]])) (.split 45 (.split 34 (.cover [[0, 16, 32, 49], [3, 4, 20], [7, 8, 27], [9, 10, 19], [11, 12, 31, 41], [14, 15], [23], [26], [30, 40]]) (.cover [[0, 1, 17, 33, 49], [2, 3, 19, 51], [4, 14], [7, 8, 24], [9, 10], [11, 12, 31, 41], [15, 16, 32], [18, 27], [20, 30, 40], [23, 43], [26]])) (.split 36 (.split 40 (.split 44 (.cover [[0, 1, 17, 33, 49], [2, 18, 51], [7, 8], [9, 29], [12, 32], [13, 14], [15, 16], [23], [26]]) (.cover [[0, 1, 17, 33, 49], [2, 18, 34, 51], [7, 8, 24], [9, 25], [12, 32], [13, 14], [15, 16], [23, 43], [26, 27], [28, 29]])) (.cover [[0, 1, 17, 33, 49], [2, 18, 34, 51], [7, 8, 24], [9, 10, 29], [11, 12, 31, 41], [13, 14, 30], [15, 16, 32], [23, 43], [25, 44], [26, 27], [28]])) (.cover [[0, 1, 17, 33, 49], [2, 3, 19, 35, 51], [4, 13, 14], [7, 8, 24], [9, 10, 29], [11, 12, 31, 41], [15, 16, 32], [18, 27, 28], [20, 30, 40], [23, 43], [25, 34, 44], [26]])))) (.cover [[0, 1, 17, 33, 49], [2, 3, 19, 35, 51], [4, 5, 14], [6, 7, 16, 26], [8, 9, 18, 28], [10, 11, 20, 30, 40], [12, 21, 22, 31, 41], [13, 29, 45, 46], [15, 32, 48], [23, 24, 43], [25, 34, 44], [27], [36, 37]])))))

theorem ready13 : verify 13 13 (List.range 52) cell13=true :=
  by decide +kernel

theorem bound13 (S : Finset Nat) (subset : ∀ a∈S,a<52) (independent : Independent 13 S) :
    S.card≤13 :=
  sound ready13 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

#print axioms bound13
end Erdos556External.C32ContactCertificates


namespace Erdos556External.C32ContactCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cell14 : Certificate :=
  .split 44 (.split 55 (.split 51 (.cover [[1, 2, 19, 36, 53], [5, 6], [7, 8, 18, 29], [9, 10, 27], [13, 24, 35, 46], [14, 15, 32, 49], [25, 26, 47], [28], [30, 31, 48], [39], [42]]) (.split 41 (.split 48 (.cover [[0, 1, 18, 35], [2, 19, 36, 53], [5, 15, 16], [8, 9], [10, 32, 42], [13, 46], [17, 28], [25], [29], [39, 50]]) (.split 42 (.cover [[0, 1, 18, 35], [2, 19, 36, 53], [5, 15, 16], [8, 25, 26], [13, 46], [14, 49], [17, 28], [27], [29, 30, 47], [39, 50]]) (.cover [[0, 1, 18, 35], [2, 19, 36, 53], [5, 15, 16], [8, 9, 26], [10, 27], [13, 46], [14, 31, 32, 49], [17, 28], [25, 47], [29, 30], [39, 50]]))) (.cover [[0, 1, 18, 35, 52], [2, 19, 36, 53], [5, 6, 16], [7, 8, 25], [9, 10, 27], [13, 24, 46], [14, 15, 32, 49], [17, 28], [26, 47, 48], [29, 30], [31, 42], [39, 40, 50]]))) (.split 53 (.cover [[0, 17, 51], [3, 4, 14], [5, 6, 16], [7, 8, 25], [9, 10, 20, 31, 42], [13, 24, 46], [15, 32, 49, 50], [21, 38, 39], [26, 27, 37, 48], [28, 29], [30, 47], [40, 41]]) (.split 41 (.cover [[0, 1, 18, 35], [2, 3, 20, 37, 54], [4, 5, 15], [8, 9, 19, 30], [10, 21, 31, 32, 42], [13, 46], [14, 48, 49], [16, 17], [25, 26, 36, 47], [27, 38], [28, 29], [39, 50]]) (.cover [[0, 1, 18, 35, 52], [2, 3, 20, 37, 54], [4, 5, 15], [6, 7, 17, 28], [8, 9, 19, 30], [10, 21, 31, 32, 42], [13, 24, 46], [14, 48, 49], [16, 50, 51], [25, 26, 36, 47], [27, 38], [29], [39, 40]])))) (.split 42 (.split 55 (.split 46 (.cover [[0, 1, 18, 52], [2, 19, 53], [5, 6, 16], [7, 8], [11, 12, 22, 33], [14, 15, 49], [17, 34, 51], [23, 40, 41], [26, 27, 48], [30], [39, 50]]) (.cover [[0, 1, 18, 35, 52], [2, 19, 36, 53], [5, 6, 16], [7, 8, 25], [11, 12, 22, 33], [13, 23, 24, 34, 45], [14, 15, 49], [17, 28], [26, 27, 48], [29, 30, 47], [39, 40, 50], [41, 51]])) (.split 53 (.cover [[0, 17, 34, 51], [3, 4, 14], [5, 6, 16], [7, 8, 25], [11, 12, 22, 33], [13, 23, 24, 45], [15, 49, 50], [26, 27, 37, 48], [28, 29, 46], [30, 47], [38, 39], [40, 41]]) (.split 46 (.cover [[0, 1, 18, 52], [2, 3, 37, 54], [4, 5, 15], [6, 7, 17], [8, 19, 30], [11, 12, 22, 33], [14, 48, 49], [16, 34, 51], [23, 40, 41], [26, 27], [38, 39], [50]]) (.cover [[0, 1, 18, 35, 52], [2, 3, 37, 54], [4, 5, 15], [6, 7, 17, 28], [8, 19, 29, 30], [11, 12, 22, 33], [13, 23, 24, 34, 45], [14, 48, 49], [16, 50, 51], [25, 26, 36, 47], [27, 38], [39, 40], [41]])))) (.split 41 (.split 55 (.split 50 (.cover [[0, 1, 18, 35], [2, 19, 36, 53], [5, 22], [8, 9, 26], [10, 11, 43], [12, 13, 34, 45], [14, 31, 48], [17, 28], [25, 46, 47], [27], [29, 30]]) (.split 39 (.split 33 (.cover [[0, 1, 18, 35], [2, 19, 36, 53], [8, 9, 26], [10, 27], [13, 45, 46], [14, 31, 48], [17, 28], [25, 47], [29, 30]]) (.cover [[0, 1, 18, 35], [2, 19, 36, 53], [8, 9, 26], [10, 11, 32, 43], [12, 13, 34, 45], [14, 15], [16, 17], [25, 46, 47], [27, 48], [28, 29], [30, 31]])) (.cover [[0, 1, 18, 35], [2, 19, 36, 53], [5, 15, 16], [8, 9, 26], [10, 11, 32, 43], [12, 13, 34, 45], [14, 31, 48, 49], [17, 28], [22, 33], [25, 46, 47], [27], [29, 30]]))) (.split 53 (.cover [[0, 17, 34], [3, 4, 14], [5, 15, 16], [8, 9, 26], [10, 11, 21, 32, 43], [12, 13, 45], [20, 30, 31], [22, 33], [25, 46, 47], [27, 37, 38, 48], [28, 29], [39, 49, 50]]) (.cover [[0, 1, 18, 35], [2, 3, 20, 37, 54], [4, 5, 15], [8, 9, 19, 30], [10, 11, 21, 32, 43], [12, 13, 34, 45], [14, 31, 48, 49], [16, 17], [22, 33], [25, 26, 36, 47], [27, 38], [28, 29, 46], [39, 50]]))) (.split 55 (.split 51 (.cover [[1, 2, 19, 36, 53], [5, 6, 23], [7, 8, 18, 29], [9, 10, 27], [11, 12, 22], [13, 24, 35, 45, 46], [14, 15, 32, 49], [25, 26, 47], [28], [30, 31, 48], [39], [43]]) (.split 46 (.split 43 (.cover [[0, 1, 18, 52], [2, 19, 53], [5, 6, 16], [7, 8], [9, 26, 27], [12, 23, 34], [14, 15, 49], [17], [30, 31, 48], [39, 40, 50]]) (.cover [[0, 1, 18, 52], [2, 19, 53], [5, 6, 16], [7, 8], [9, 10, 27], [11, 12, 22, 33], [14, 15, 32, 49], [17, 34], [23, 40], [26, 48], [30, 31], [39, 50]])) (.split 43 (.cover [[0, 1, 18, 35, 52], [2, 19, 36, 53], [5, 6, 16], [7, 8, 25], [9, 26, 27], [12, 13, 23, 34, 45], [14, 15, 49], [17, 28], [24], [29, 30, 47], [31, 48], [39, 40, 50]]) (.cover [[0, 1, 18, 35, 52], [2, 19, 36, 53], [5, 6, 16], [7, 8, 25], [9, 10, 27], [11, 12, 22, 33], [13, 23, 24, 34, 45], [14, 15, 32, 49], [17, 28], [26, 47, 48], [29, 30], [31], [39, 40, 50]])))) (.split 38 (.split 46 (.split 50 (.cover [[0, 1, 18, 52], [2, 19, 53, 54], [5, 6, 23], [7, 8], [9, 10, 31], [11, 12, 22], [14], [17, 34], [26], [30], [43]]) (.cover [[0, 1, 18, 52], [2, 19, 53, 54], [5, 6, 16], [7, 8], [9, 10, 31], [11, 12, 22, 33], [14, 15, 32], [17, 34, 51], [23, 40], [26], [30], [43]])) (.cover [[0, 1, 18, 35, 52], [2, 19, 36, 53, 54], [5, 6, 16], [7, 8, 25], [9, 10, 31], [11, 12, 22, 33], [13, 23, 24, 34, 45], [14, 15, 32], [17, 28], [26, 47], [29, 30], [40, 50, 51], [43]])) (.cover [[0, 1, 18, 35, 52], [2, 3, 20, 37, 54], [4, 5, 15], [6, 7, 17, 28], [8, 9, 19, 30], [10, 11, 21, 32, 43], [12, 13, 23, 34, 45], [14, 31, 48, 49], [16, 33, 50, 51], [22, 39, 40], [24, 25, 46], [26, 27], [29, 47], [36, 53]])))))

theorem ready14 : verify 14 14 (List.range 56) cell14=true :=
  by decide +kernel

theorem bound14 (S : Finset Nat) (subset : ∀ a∈S,a<56) (independent : Independent 14 S) :
    S.card≤14 :=
  sound ready14 S (fun v hv=>List.mem_range.mpr (subset v hv)) independent

#print axioms bound14
end Erdos556External.C32ContactCertificates


namespace Erdos556External.C18FourContact
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C32ContactCertificates
open scoped BigOperators
set_option autoImplicit false
universe u

theorem capacity {p : Nat} (low : 12≤p) (high : p≤29) (S : Finset Nat)
    (range : ∀ v∈S,v<4*(p+1)) (independent : Independent (p+1) S) :
    S.card≤p+1 := by
  by_cases large : 14≤p
  · exact C20FourContact.capacity large high S range independent
  have value : p=12 ∨ p=13 := by omega
  rcases value with rfl|rfl
  · exact bound13 S range independent
  · exact bound14 S range independent

theorem selected {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (wide : 9≤q) (low : 12≤p) (roof : p≤29) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+1 :=
  C32FourContactBound.from_independence G P Q apart absent wide (capacity low roof)

#print axioms selected
end Erdos556External.C18FourContact


/-! Christian Hissibini, private. Reduction to nine edges using the four-contact bound and reciprocal internal neighbor bounds. -/

namespace Erdos556External.C18ShortenNine
open Erdos556.OddWindows
open scoped Classical
universe u
set_option autoImplicit false

macro "c18OutsidePathFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsidePath name.getId))

theorem shorten_nine {V : Type u} [Fintype V] {edge : V → V → Prop}
    {p q δ : Nat} (symmetric : ∀ {x y},edge x y → edge y x)
    (loopless : ∀ x,¬edge x x)
    (degree : ∀ x,δ ≤ Fintype.card {y // edge x y})
    (margin : Fintype.card V+1 ≤ 4*δ) (pLong : 12≤p) (roof : p≤29)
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
  have inhabit : ∃ k,(c18OutsidePathFact% Erdos556External.ShortOutsidePath.Eligible) edge allowed (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) k := by
    refine ⟨q,long,Q,rfl,rfl,?_⟩
    intro j ⟨i,same⟩
    exact apart i j same
  obtain ⟨k,⟨lower,T,first,last,inside⟩,minimum⟩ := (c18OutsidePathFact% Erdos556External.ShortOutsidePath.recruit_minimum) inhabit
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
    have contacts := C18FourContact.selected G (q:=9) P T0 apart0 noExtension (by decide) pLong roof
    change (∑ a : Fin 4,PathDoubleSweep.contacts P (T0.vertex (rows a)))≤p+1 at contacts
    have internal : ∀ a : Fin 4,
        Fintype.card {j : Fin (k+1) // edge (T.vertex (pick a)) (T.vertex j)} ≤ 4 := by
      intro a
      exact (c18OutsidePathFact% Erdos556External.ShortOutsidePath.internal_neighbor_bound) wide (fun {a b : V} (h : edge a b) => symmetric h)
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
        have f := (c18OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
          wide (fun {a b : V} (h : edge a b)=>symmetric h) loopless T first last inside minimum i x.val x.property
        have r := (c18OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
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
        have allowed := (c18OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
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
        have band := (c18OutsidePathFact% Erdos556External.ShortOutsidePath.neighbor_band)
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
      have pBound : Fintype.card CP≤p+1 := by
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
      have partition := (c18OutsidePathFact% Erdos556External.ShortOutsidePath.cover_card) (fun x : C => onP x.val.2) (fun x => onT x.val.2)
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

end Erdos556External.C18ShortenNine


/-! Christian Hissibini, private. Reduction to eight edges at surplus one for the C18 profile.
The argument of C24ShortenEight needs only 2δ > p + 6 for the common-neighbor
step. All the other bounds use the extended C18 four-contact window. -/

namespace Erdos556External.C18ShortenEight
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "c18OrdinaryEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (c18OrdinaryEightFact% Erdos556External.ShortOutsideEight.Band)

theorem shorten_with_reserve {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin : Fintype.card V+1≤4*δ) (stock : p+7≤2*δ) (pLong : 12≤p) (roof : p≤29)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (long:3 ≤ q)
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P):
    ∃r:Nat,3 ≤ r ∧ r ≤ 8 ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  classical
  let allowed:V → Prop:=fun v=>∀i,P.vertex i≠v
  have inhabit:∃k,(shortFact% Erdos556External.ShortOutsidePath.Eligible) G.Adj allowed
      (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) k:=⟨q,long,Q,rfl,rfl,fun j i=>apart i j⟩
  obtain ⟨k,⟨lower,T,first,last,inside⟩,minimal⟩:=
    (shortFact% Erdos556External.ShortOutsidePath.recruit_minimum) inhabit
  have noP:∀i j,P.vertex i≠T.vertex j:=fun i j=>inside j i
  have cap:k ≤ 9 := by
    by_contra large
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=C18ShortenNine.shorten_nine
      (fun {_ _} e=>e.symm) (fun _ e=>G.irrefl e) minimumDegree margin pLong (by omega) P T lower noP absent
    exact minimal r (by omega) ⟨lo,R,start.trans first,finish.trans last,fun j i=>support i j⟩
  refine ⟨k,lower,?_,T,first,last,noP⟩
  by_contra tooLong
  have nine:k=9:=by omega
  subst k
  let pick:Fin 4 → Fin 10:=fun a=>⟨3*a.val,by have h:=a.isLt;omega⟩
  let CP:Fin 4 → Nat:=fun r=>contacts P (T.vertex (pick r))
  let CQ:Fin 4 → Nat:=fun r=>contacts T (T.vertex (pick r))
  let lifted:=liftOutside P T noP
  let Z:=Exterior P T noP
  let W:Fin 4 → Outside P:=fun r=>⟨T.vertex (pick r),fun i=>noP i _⟩
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts lifted (W r)
  have pBound : (∑ r : Fin 4,CP r)≤p+1 :=
    C18FourContact.selected G P T noP absent (by decide) pLong (by omega)
  let neighbors (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))
  let allowedBand (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>Band (3*r.val) j.val ∧ Band j.val (3*r.val))
  have subset (r : Fin 4) : neighbors r⊆allowedBand r := by
    intro j member
    have edge : G.Adj (T.vertex (pick r)) (T.vertex j) := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (c18OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal (pick r) j edge,
      (c18OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal j (pick r) edge.symm⟩
  have physical (r : Fin 4) : CQ r=(neighbors r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have qEach (r : Fin 4) : CQ r≤(if r=0 ∨ r=3 then 3 else 2) := by
    have finiteIndices : ∀ r : Fin 4, (allowedBand r).card≤(if r=0 ∨ r=3 then 3 else 2) := by decide +kernel
    exact (physical r).trans_le ((Finset.card_le_card (subset r)).trans (finiteIndices r))
  have split (r:Fin 4):δ ≤ CP r+CQ r+CZ r := by
    have lower:=minimumDegree (T.vertex (pick r))
    have equality:=ShortWindowDetours.two_path_degree_split G P T noP (W r)
    change TwoPathExtension.degree G.Adj (T.vertex (pick r))=CP r+CQ r+CZ r at equality
    omega
  have physicalOrder:Fintype.card V=p+11+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside lifted
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=10+Nat.card Z at second
    omega
  let row (r : Fin 4) (z : Z) : Prop := G.Adj (T.vertex (pick r)) z.val.val
  let S (r : Fin 4) : Finset Z := Finset.univ.filter (row r)
  have edgeAt {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have onlyEnds (a b : Fin 4) (ordered : a.val<b.val) (z : Z)
      (ea : row a z) (eb : row b z) : a=0 ∧ b=3 := by
    have cannot : ¬3*b.val+1≤9+3*a.val := by
      intro room
      have offT : ∀ j,T.vertex j≠z.val.val := by
        intro j same
        exact z.property j (Subtype.ext same)
      obtain ⟨r,_,lo,sh,R,start,finish,support⟩ := PathSegmentSplice.fresh_shortcut T (pick a) (pick b)
        (by dsimp only [pick];omega) (by simpa only [pick] using room) z.val.val offT ea eb.symm
      apply minimal r sh
      refine ⟨lo,R,start.trans first,finish.trans last,?_⟩
      intro t i
      rcases support t with ⟨j,same⟩ | same
      · rw [same];exact noP i j
      · rw [same];exact z.val.property i
    have aa := a.isLt
    have bb := b.isLt
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  have empty {a b : Fin 4} (ordered : a.val<b.val) (notEnds : ¬(a=0 ∧ b=3)) :
      (S a∩S b).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp member
    exact notEnds (onlyEnds a b ordered z (edgeAt ha) (edgeAt hb))
  have counted (r : Fin 4) : CZ r=(S r).card := by
    have carried := ShortWindowDetours.exterior_contacts G P T noP (W r)
    change CZ r=Nat.card {z : Z // row r z} at carried
    exact carried.trans (Nat.card_eq_fintype_card.trans ((fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)))
  have count := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have unionBound : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  have c01 := empty (a := 0) (b := 1) (by decide) (by decide)
  have c02 := empty (a := 0) (b := 2) (by decide) (by decide)
  have c12 := empty (a := 1) (b := 2) (by decide) (by decide)
  have c13 := empty (a := 1) (b := 3) (by decide) (by decide)
  have c23 := empty (a := 2) (b := 3) (by decide) (by decide)
  have h0:=split 0
  have h1:=split 1
  have h2:=split 2
  have h3:=split 3
  have q0:=qEach 0
  have q1:=qEach 1
  have q2:=qEach 2
  have q3:=qEach 3
  rw [(c18OrdinaryEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pBound
  rw [←counted 0,←counted 1,←counted 2,←counted 3] at count
  simp at q0 q1 q2 q3
  have noThree (i j : Fin 10) (far : i.val+3<j.val) (a b : Z) (ab : G.Adj a.val.val b.val.val)
      (enter : G.Adj (T.vertex i) a.val.val) (leave : G.Adj b.val.val (T.vertex j)) : False := by
    have ends : T.vertex i≠T.vertex j := fun equal=>by
      have val := congrArg Fin.val (T.injective equal)
      omega
    have freshA (k : Fin 10) : T.vertex k≠a.val.val :=
      fun equal=>a.property k (Subtype.ext equal)
    have freshB (k : Fin 10) : T.vertex k≠b.val.val :=
      fun equal=>b.property k (Subtype.ext equal)
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [T.vertex i,a.val.val,b.val.val,T.vertex j]
      ⟨by simp [List.nodup_cons,ends,freshA,freshB,G.ne_of_adj ab,
          fun k=>(freshA k).symm,fun k=>(freshB k).symm],
        .cons enter (.cons ab (.cons leave (.single _)))⟩ rfl
    have interior (t : Fin 4) (positive : 0<t.val) (bound : t.val<3) :
        (∀ k,T.vertex k≠R.vertex t) ∧ (∀ k,P.vertex k≠R.vertex t) := by
      have positions : t=1 ∨ t=2 := by omega
      rcases positions with rfl|rfl
      · exact ⟨freshA,a.val.property⟩
      exact ⟨freshB,b.val.property⟩
    obtain ⟨U,starts,ends,support⟩ := PathSegmentSplice.replace_segment T R (by decide) i j
      (by omega) rfl rfl (fun t lo hi=>(interior t lo hi).1)
    apply minimal (9-j.val+i.val+3) (by omega)
    refine ⟨by omega,U,starts.trans first,ends.trans last,?_⟩
    intro t k
    rcases support t with ⟨s,equal⟩|⟨s,positive,bound,equal⟩
    · rw [equal]
      exact noP k s
    rw [equal]
    exact (interior s positive bound).2 k
  let C := S 0∩S 3
  have wFirst (w : Z) (hw : w∈C) : G.Adj (T.vertex 0) w.val.val :=
    edgeAt (Finset.mem_inter.mp hw).1
  have wLast (w : Z) (hw : w∈C) : G.Adj (T.vertex 9) w.val.val :=
    edgeAt (Finset.mem_inter.mp hw).2
  have absentEverywhere (w z : Z) (hw : w∈C) (wz : G.Adj w.val.val z.val.val) (r : Fin 4) : z∉S r := by
    intro present
    have reach := edgeAt present
    have positions : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases positions with rfl|rfl|rfl|rfl
    · exact noThree 0 9 (by decide) z w wz.symm reach (wLast w hw).symm
    · exact noThree 3 9 (by decide) z w wz.symm reach (wLast w hw).symm
    · exact noThree 0 6 (by decide) w z wz (wFirst w hw) reach.symm
    exact noThree 0 9 (by decide) w z wz (wFirst w hw) reach.symm
  have shortcut (u v : V) (start : G.Adj (T.vertex 0) u) (mid : G.Adj u v)
      (stop : G.Adj v (T.vertex 9)) (uLast : u≠T.vertex 9) (firstV : T.vertex 0≠v)
      (freshU : ∀ i,P.vertex i≠u) (freshV : ∀ i,P.vertex i≠v) : False := by
    let route := [T.vertex 0,u,v,T.vertex 9]
    have endsApart : T.vertex 0≠T.vertex 9 :=
      fun eq=>(by decide : (0 : Fin 10)≠9) (T.injective eq)
    have once : route.Nodup := by
      simp [route,List.nodup_cons,G.ne_of_adj start,G.ne_of_adj mid,G.ne_of_adj stop,
        endsApart,uLast,firstV]
    have chain : Erdos556Splices.Chain G.Adj route :=
      .cons start (.cons mid (.cons stop (.single _)))
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ rfl
    apply minimal 3 (by omega)
    refine ⟨by omega,R,first,last,?_⟩
    intro t i
    have member : R.vertex t∈route := List.getElem_mem _
    simp only [route,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h
    · rw [h];exact noP i 0
    · rw [h];exact freshU i
    · rw [h];exact freshV i
    rw [h];exact noP i 9
  have noTwo (i j : Fin 10) (far : i.val+2<j.val) (extra : 3≤9-j.val+i.val+2)
      (w : Z) (enter : G.Adj (T.vertex i) w.val.val) (leave : G.Adj w.val.val (T.vertex j)) : False := by
    have ends : T.vertex i≠T.vertex j := fun equal=>by
      have val := congrArg Fin.val (T.injective equal)
      omega
    have fresh (k : Fin 10) : T.vertex k≠w.val.val :=
      fun equal=>w.property k (Subtype.ext equal)
    let R : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [T.vertex i,w.val.val,T.vertex j]
      ⟨by simp [List.nodup_cons,ends,fresh,fun k=>(fresh k).symm],
        .cons enter (.cons leave (.single _))⟩ rfl
    have middle (k : Fin 3) (positive : 0<k.val) (inside : k.val<2) : k=1 := Fin.ext (by omega)
    obtain ⟨U,starts,ends,support⟩ := PathSegmentSplice.replace_segment T R (by decide) i j
      (by omega) rfl rfl (by intro k positive inside; rw [middle k positive inside];exact fresh)
    apply minimal (9-j.val+i.val+2) (by omega)
    refine ⟨extra,U,starts.trans first,ends.trans last,?_⟩
    intro t k
    rcases support t with ⟨j,equal⟩|⟨j,pos,inside,equal⟩
    · rw [equal]; exact noP k j
    rw [equal,middle j pos inside]
    exact w.val.property k
  have commonCore (w : Z) (hw : w∈C) : contacts T w.val.val≤2 := by
    let hitsAtCore : Finset (Fin 10) := Finset.univ.filter (fun j=>G.Adj w.val.val (T.vertex j))
    have countCore : contacts T w.val.val=hitsAtCore.card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    have noOne : ¬G.Adj w.val.val (T.vertex 1) := by
      intro edge
      exact shortcut (T.vertex 1) w.val.val (T.step 0) edge.symm (wLast w hw).symm
        (fun eq=>(by decide : (1 : Fin 10)≠9) (T.injective eq))
        (fun eq=>w.property 0 (Subtype.ext eq)) (fun i=>noP i 1) w.val.property
    have noEight : ¬G.Adj w.val.val (T.vertex 8) := by
      intro edge
      exact shortcut w.val.val (T.vertex 8) (wFirst w hw) edge (T.step 8)
        (fun eq=>w.property 9 (Subtype.ext eq.symm))
        (fun eq=>(by decide : (0 : Fin 10)≠8) (T.injective eq)) w.val.property (fun i=>noP i 8)
    have sub : hitsAtCore⊆({0,9} : Finset (Fin 10)) := by
      intro i inside
      have hit := (Finset.mem_filter.mp inside).2
      by_cases zero : i=0
      · simp [zero]
      by_cases last : i=9
      · simp [last]
      by_cases one : i=1
      · exact (noOne (one ▸ hit)).elim
      by_cases eight : i=8
      · exact (noEight (eight ▸ hit)).elim
      have valZero : i.val≠0 := fun h=>zero (Fin.ext h)
      have valOne : i.val≠1 := fun h=>one (Fin.ext h)
      have valEight : i.val≠8 := fun h=>eight (Fin.ext h)
      have valLast : i.val≠9 := fun h=>last (Fin.ext h)
      have bound := i.isLt
      by_cases low : i.val=2
      · exact (noTwo i 9 (by omega) (by omega) w hit.symm (wLast w hw).symm).elim
      exact (noTwo 0 i (by omega) (by omega) w (wFirst w hw) hit).elim
    rw [countCore]
    exact (Finset.card_le_card sub).trans (show ({0,9} : Finset (Fin 10)).card≤2 from by decide)
  have chooseNeighbor (w : Z) (hw : w∈C) : ∃ z : Z,G.Adj w.val.val z.val.val := by
    by_contra! empty
    have sparse := BicycleLengthBound.contacts_sparse G P absent w.val.val w.val.property
    have core := commonCore w hw
    have degree := minimumDegree w.val.val
    rw [ShortWindowDetours.two_path_degree_split G P T noP w.val,
      Even47DetourIncidence.exterior_rows G P T noP (fun _=>w.val) 0] at degree
    change δ≤contacts P w.val.val+contacts T w.val.val+
      Fintype.card {z : Z // G.Adj w.val.val z.val.val} at degree
    have zero : Fintype.card {z : Z // G.Adj w.val.val z.val.val}=0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun z=>empty z.val z.property⟩
    omega
  have shared (w v z : Z) (hw : w∈C) (hv : v∈C) (different : w≠v)
      (wz : G.Adj w.val.val z.val.val) (vz : G.Adj v.val.val z.val.val) : False := by
    have sep (u : Z) (i : Fin 10) : T.vertex i≠u.val.val :=
      fun eq=>u.property i (Subtype.ext eq)
    have dv : w.val.val≠v.val.val := fun eq=>different (Subtype.ext (Subtype.ext eq))
    have ab : T.vertex 0≠T.vertex 9 :=
      fun eq=>(by decide : (0 : Fin 10)≠9) (T.injective eq)
    let path := [T.vertex 0,w.val.val,z.val.val,v.val.val,T.vertex 9]
    have once : path.Nodup := by
      simp [path,List.nodup_cons,sep,ab,dv,G.ne_of_adj wz,G.ne_of_adj vz.symm,
        fun (u : Z) (i : Fin 10)=>Ne.symm (sep u i)]
    have chain : Erdos556Splices.Chain G.Adj path :=
      .cons (wFirst w hw) (.cons wz (.cons vz.symm (.cons (wLast v hv).symm (.single _))))
    let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList path ⟨once,chain⟩ rfl
    apply minimal 4 (by omega)
    refine ⟨by omega,R,first,last,?_⟩
    intro t i
    have member : R.vertex t∈path := List.getElem_mem _
    simp only [path,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h
    · rw [h];exact noP i 0
    · rw [h];exact w.val.property i
    · rw [h];exact z.val.property i
    · rw [h];exact v.val.property i
    rw [h];exact noP i 9
  let U := ((S 0∪S 1)∪S 2)∪S 3
  let F := (Finset.univ : Finset Z) \ U
  let choose (w : {z : Z // z∈C}) : {z : Z // z∈F} := by
    let z := Classical.choose (chooseNeighbor w.val w.property)
    refine ⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro mem
    have wz := Classical.choose_spec (chooseNeighbor w.val w.property)
    change z∈((S 0∪S 1)∪S 2)∪S 3 at mem
    simp only [Finset.mem_union] at mem
    rcases mem with ((a|b)|c)|d
    · exact absentEverywhere w.val z w.property wz 0 a
    · exact absentEverywhere w.val z w.property wz 1 b
    · exact absentEverywhere w.val z w.property wz 2 c
    exact absentEverywhere w.val z w.property wz 3 d
  have once : Function.Injective choose := by
    intro w v same
    apply Subtype.ext
    by_contra different
    have hit := congrArg Subtype.val same
    have firstLink : G.Adj w.val.val.val (choose w).val.val.val :=
      Classical.choose_spec (chooseNeighbor w.val w.property)
    have lastLink : G.Adj v.val.val.val (choose v).val.val.val :=
      Classical.choose_spec (chooseNeighbor v.val v.property)
    rw [←hit] at lastLink
    exact shared w.val v.val (choose w).val w.property v.property different firstLink lastLink
  have ledger := Fintype.card_le_of_injective choose once
  rw [Fintype.card_of_subtype C (fun _=>Iff.rfl),Fintype.card_of_subtype F (fun _=>Iff.rfl)] at ledger
  have rest : F.card=Fintype.card Z-U.card := by
    dsimp [F]
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
  change U.card≤Fintype.card Z at unionBound
  change CZ 0+CZ 1+CZ 2+CZ 3≤U.card+
    (S 0∩S 1).card+(S 0∩S 2).card+C.card+(S 1∩S 2).card+
    (S 1∩S 3).card+(S 2∩S 3).card at count
  omega

theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin : Fintype.card V+1≤4*δ) (stock : 12≤δ) (pLong : 12≤p) (roof : p≤15)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (long:3 ≤ q)
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P):
    ∃r:Nat,3 ≤ r ∧ r ≤ 8 ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  exact shorten_with_reserve G minimumDegree margin (by omega) pLong (by omega) P Q long apart absent

#print axioms shorten_with_reserve
#print axioms shorten_eight

end Erdos556External.C18ShortenEight
