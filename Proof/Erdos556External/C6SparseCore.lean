module
import all Erdos556External.C6ShortCyclePaths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! The minimum-degree branch of the structural bound for C₆ on K₂₁.
Christian Hissibini. Count each oriented path by its middle dart and its
two actual arms. The consumer for arbitrary graphs will delete a vertex
of degree at most two and will need a separate base on nine vertices. -/
namespace Erdos556External.C6SparseCore

open C6ShortCyclePaths Erdos556.OddWindows SimpleGraph
open scoped BigOperators
set_option autoImplicit false
universe u

private abbrev Arm {V : Type u} (G : SimpleGraph V) (a b : V) :=
  {x : G.neighborSet a // x.val ≠ b}

private abbrev Arms {V : Type u} {G : SimpleGraph V} (d : G.Dart) :=
  Arm G d.fst d.snd × Arm G d.snd d.fst

private theorem no_common_across_edge {V : Type u} {G : SimpleGraph V}
    (no3 : ¬ HasCycle G 3) {a b v : V}
    (ab : G.Adj a b) (bv : G.Adj b v) (va : G.Adj v a) : False := by
  apply no3
  let vertices (i : Fin 3) : V := if i.val = 0 then a else if i.val = 1 then b else v
  refine ⟨vertices, ?_, ?_⟩
  · intro i j equal
    have h₁ := ab.ne
    have h₂ := bv.ne
    have h₃ := va.ne'
    fin_cases i <;> fin_cases j <;> simp_all [vertices]
  · intro i
    fin_cases i
    · simpa [vertices, Erdos556.next] using ab
    · simpa [vertices, Erdos556.next] using bv
    · simpa [vertices, Erdos556.next] using va

private def joinArms {V : Type u} {G : SimpleGraph V} (no3 : ¬ HasCycle G 3)
    (d : G.Dart) (ends : Arms d) : Path G.Adj 4 := by
  let x := ends.1.val.val
  let y := ends.2.val.val
  have ax : G.Adj d.fst x := ends.1.val.property
  have by' : G.Adj d.snd y := ends.2.val.property
  have xb : x ≠ d.snd := ends.1.property
  have ay : d.fst ≠ y := ends.2.property.symm
  have xy : x ≠ y := by
    intro equal
    exact no_common_across_edge no3 d.adj by' (by simpa only [equal] using ax.symm)
  exact Erdos556.IndexedPaths.ofList [x,d.fst,d.snd,y]
    ⟨by simp [List.nodup_cons, ax.ne', d.fst_ne_snd, by'.ne, xb, ay, xy],
      .cons ax.symm (.cons d.adj (.cons by' (.single _)))⟩ rfl

private theorem path_ext {V : Type u} {G : SimpleGraph V} {p q : Path G.Adj 4}
    (equal : p.vertex = q.vertex) : p = q := by
  cases p
  cases q
  cases equal
  rfl

private def middleEquiv {V : Type u} {G : SimpleGraph V} (no3 : ¬ HasCycle G 3) :
    Path G.Adj 4 ≃ Σ d : G.Dart, Arms d where
  toFun p :=
    ⟨⟨(p.vertex 1,p.vertex 2),p.step 1⟩,
      ⟨⟨p.vertex 0,(p.step 0).symm⟩, fun h => (by decide : (0 : Fin 4) ≠ 2) (p.injective h)⟩,
      ⟨⟨p.vertex 3,p.step 2⟩, fun h => (by decide : (3 : Fin 4) ≠ 1) (p.injective h)⟩⟩
  invFun d := joinArms no3 d.1 d.2
  left_inv := by
    intro p
    apply path_ext
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,ab⟩,⟨⟨x,ax⟩,xb⟩,⟨⟨y,by'⟩,ya⟩⟩
    rfl

section

variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem arm_card (a b : V) (ab : G.Adj a b) :
    Nat.card (Arm G a b) = G.degree a - 1 := by
  classical
  let v : G.neighborSet a := ⟨b,ab⟩
  let equiv : Arm G a b ≃ {w : G.neighborSet a // ¬ w = v} :=
    { toFun := fun x => ⟨x.val, fun h => x.property (congrArg Subtype.val h)⟩
      invFun := fun x => ⟨x.val, fun h => x.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, G.card_neighborSet_eq_degree]

private theorem path_count (no3 : ¬ HasCycle G 3) :
    Nat.card (Path G.Adj 4) = ∑ d : G.Dart, (G.degree d.fst-1)*(G.degree d.snd-1) := by
  classical
  rw [Nat.card_congr (middleEquiv no3), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro d _
  change Nat.card (Arm G d.fst d.snd × Arm G d.snd d.fst) = _
  rw [Nat.card_prod, arm_card G _ _ d.adj, arm_card G _ _ d.adj.symm]

private theorem degree_dart_sum (f : V → Nat) :
    (∑ d : G.Dart, f d.fst) = ∑ v : V, G.degree v * f v := by
  classical
  let split : G.Dart ≃ Σ v : V, G.neighborSet v :=
    { toFun := fun d => ⟨d.fst,d.snd,d.adj⟩
      invFun := fun v => ⟨(v.1,v.2.val),v.2.property⟩
      left_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl
      right_inv := by rintro ⟨a,b,h⟩; rfl }
  calc
    _ = ∑ d : Σ v : V, G.neighborSet v, f d.1 :=
      Fintype.sum_equiv split _ _ (fun _ => rfl)
    _ = _ := by
      simp [Fintype.sum_sigma, Finset.sum_const, Nat.nsmul_eq_mul, G.card_neighborSet_eq_degree]

private theorem path_budget (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4)
    (no6 : ¬ HasCycle G 6) :
    Nat.card (Path G.Adj 4) + 2*G.edgeFinset.card ≤ Fintype.card V*(Fintype.card V-1) := by
  classical
  let toNonedge := endpointEmbedding G no3 no4 no6
  let f (p : Path G.Adj 4) : Gᶜ.Dart :=
    ⟨(toNonedge p).val, (G.compl_adj _ _).2 (toNonedge p).property⟩
  have unique : Function.Injective f := by
    intro p q equal
    apply toNonedge.injective
    apply Subtype.ext
    exact congrArg (fun d : Gᶜ.Dart => d.toProd) equal
  have bounded : Nat.card (Path G.Adj 4) ≤ Fintype.card Gᶜ.Dart := by
    simpa only [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f unique
  have orderedCount : Fintype.card Gᶜ.Dart + 2*G.edgeFinset.card = Fintype.card V*(Fintype.card V-1) := by
    calc
      _ = ∑ v : V, (Gᶜ.degree v + G.degree v) := by
        rw [Finset.sum_add_distrib, ← (Gᶜ).dart_card_eq_sum_degrees, G.sum_degrees_eq_twice_card_edges]
      _ = ∑ _v : V, (Fintype.card V-1) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [G.degree_compl v]
        have lt := G.degree_lt_card_verts v
        omega
      _ = _ := by simp [Finset.sum_const, Nat.nsmul_eq_mul]
  omega

private theorem product_bounds {x y : Nat} (hx : 3 ≤ x) (hy : 3 ≤ y) :
    4 ≤ (x-1)*(y-1) ∧ 2*x+2*y ≤ (x-1)*(y-1)+8 := by
  have expansion : (x-1)*(y-1) = (x-3)*(y-3)+2*(x-3)+2*(y-3)+4 := by
    rw [show x-1 = (x-3)+2 by omega, show y-1 = (y-3)+2 by omega]
    ring
  omega

private theorem square_bound (d : Nat) (hd : 3 ≤ d) : 7*d ≤ d*d+12 := by
  by_cases three : d = 3
  · simp [three]
  let t := d-4
  have equal : d = t+4 := by dsimp [t]; omega
  rw [equal]
  have expansion : (t+4)*(t+4)+12 = 7*(t+4)+(t*t+t) := by ring
  omega

/-- Necessary edge bounds for a graph without triangles, quadrilaterals or hexagons. -/
private theorem core_bounds (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4)
    (no6 : ¬ HasCycle G 6) (minimum : ∀ v, 3 ≤ G.degree v) :
    let e := G.edgeFinset.card
    let n := Fintype.card V
    3*n ≤ 2*e ∧ 10*e ≤ n*(n-1) ∧ 42*e ≤ n*((n-1)+48) := by
  classical
  dsimp only
  let e := G.edgeFinset.card
  let n := Fintype.card V
  let p := Nat.card (Path G.Adj 4)
  let q := ∑ v : V, G.degree v * G.degree v
  let w (d : G.Dart) := (G.degree d.fst-1)*(G.degree d.snd-1)
  have darts : Fintype.card G.Dart = 2*e := G.dart_card_eq_twice_card_edges
  have degrees : (∑ v : V, G.degree v) = 2*e := G.sum_degrees_eq_twice_card_edges
  have size : p = ∑ d : G.Dart, w d := path_count G no3
  have bounded : p + 2*e ≤ n*(n-1) := path_budget G no3 no4 no6
  have least : 3*n ≤ 2*e := by
    have h : (∑ _v : V, (3 : Nat)) ≤ ∑ v : V, G.degree v :=
      Finset.sum_le_sum (fun v _ => minimum v)
    simpa only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, mul_comm n 3, degrees, n] using h
  have pathsLower : 4*(2*e) ≤ p := by
    have h : (∑ _d : G.Dart, (4 : Nat)) ≤ ∑ d : G.Dart, w d :=
      Finset.sum_le_sum (fun d _ => (product_bounds (minimum d.fst) (minimum d.snd)).1)
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, darts, ← size] at h
    calc
      _ = (2*e)*4 := Nat.mul_comm _ _
      _ ≤ _ := h
  have fstMoment : (∑ d : G.Dart, G.degree d.fst) = q := degree_dart_sum G (fun v=>G.degree v)
  let reverse : G.Dart ≃ G.Dart := ⟨Dart.symm,Dart.symm,Dart.symm_symm,Dart.symm_symm⟩
  have sndMoment : (∑ d : G.Dart, G.degree d.snd) = q := by
    calc
      _ = ∑ d : G.Dart, G.degree d.fst := Fintype.sum_equiv reverse _ _ (fun _ => rfl)
      _ = _ := fstMoment
  have h : (∑ d : G.Dart, (2*G.degree d.fst+2*G.degree d.snd)) ≤ ∑ d : G.Dart, (w d+8) :=
    Finset.sum_le_sum (fun d _ => (product_bounds (minimum d.fst) (minimum d.snd)).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, fstMoment, sndMoment,
    Finset.sum_add_distrib, ← size, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, darts] at h
  have integerMoment : 7*(2*e) ≤ q+n*12 := by
    have lower : (∑ v : V, 7*G.degree v) ≤ ∑ v : V, (G.degree v * G.degree v+12) :=
      Finset.sum_le_sum (fun v _ => square_bound _ (minimum v))
    simpa only [← Finset.mul_sum, degrees, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Nat.nsmul_eq_mul, q, n] using lower
  have total : 42*e ≤ n*(n-1)+n*48 := by omega
  rw [← Nat.mul_add] at total
  change 3*n≤2*e ∧ 10*e≤n*(n-1) ∧ 42*e≤n*(n-1+48)
  exact ⟨least, by omega, total⟩

/-- The dense branch in the induction for an arbitrary graph on 9–21 vertices. -/
theorem cap_of_min_degree_three (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4)
    (no6 : ¬ HasCycle G 6) (minimum : ∀ v, 3 ≤ G.degree v)
    (lower : 9 ≤ Fintype.card V) (upper : Fintype.card V ≤ 21) :
    G.edgeFinset.card ≤ 2*Fintype.card V-8 := by
  obtain ⟨degree, pairs, strengthened⟩ := core_bounds G no3 no4 no6 minimum
  generalize hc : Fintype.card V = n at lower upper degree pairs strengthened ⊢
  have cases : n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at pairs strengthened ⊢ <;> norm_num at pairs strengthened ⊢ <;> omega

end

#check cap_of_min_degree_three
#print axioms cap_of_min_degree_three

end Erdos556External.C6SparseCore
