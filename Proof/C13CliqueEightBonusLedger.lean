module
import all C13CliqueEightBonusGeometry

/-! Christian Hissibini, private. Pay for the exterior rows by
counting the exceptional near-end triples and the two mixed triples. -/
namespace Erdos556External.C13CliqueEightBonusLedger

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueEightOffRows
open C13CliqueEightLongRows C13CliqueEightBonusGeometry C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {f : Fin 8 ↪ Fin n}

noncomputable def bonus (M : Shortest G f 4) (W : Finset (Fin n)) : Finset (Fin n) :=
  W.filter (fun z=>slots M z={0,1,2} ∨ slots M z={M.length-2,M.length-1,M.length})

theorem not_marked (M : Shortest G f 4) (long : 11≤M.length) {W : Finset (Fin n)} {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (hit : z∈bonus M W) : (attachments G f z).card≤1 := by
  classical
  rcases (Finset.mem_filter.mp hit).2 with left|right
  · exact near_not_marked M long out off left
  exact near_not_marked (reverse M) long out (fresh_reverse M off) (reverse_left M long right)

theorem no_marked_contact (M : Shortest G f 4) (long : 11≤M.length)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    {W : Finset (Fin n)} {z y : Fin n}
    (zOut : z∉Set.range f) (yOut : y∉Set.range f)
    (zOff : z∉Set.range M.route.path.vertex) (yOff : y∉Set.range M.route.path.vertex)
    (zBonus : z∈bonus M W) (marked : 2≤(attachments G f y).card) :
    G.adj z y≠true := by
  classical
  rcases (Finset.mem_filter.mp zBonus).2 with left|right
  · exact near_no_marked_edge M long clique avoid zOut yOut zOff yOff left marked
  exact near_no_marked_edge (reverse M) long clique avoid zOut yOut
    (fresh_reverse M zOff) (fresh_reverse M yOff) (reverse_left M long right) marked

theorem paid (M : Shortest G f 4) (long : 11≤M.length)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (avoid : ¬G.ContainsCycle 13)
    (W : Finset (Fin n)) (out : ∀ z∈W,z∉Set.range f)
    (off : ∀ z∈W,z∉Set.range M.route.path.vertex) :
    directed G W (pathSet M)+(W.filter (fun z=>0<(attachments G f z).card)).card
      ≤ 3*W.card+(bonus M W).card+2 := by
  classical
  let left := W.filter (fun z=>slots M z={0,1,M.length})
  let right := W.filter (fun z=>slots M z={0,M.length-1,M.length})
  have leftCap : left.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xW,xRow⟩ := Finset.mem_filter.mp hx
    obtain ⟨yW,yRow⟩ := Finset.mem_filter.mp hy
    exact mixed_unique M long clique avoid (out _ xW) (out _ yW) (off _ xW) (off _ yW) xRow yRow
  have rightCap : right.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xW,xRow⟩ := Finset.mem_filter.mp hx
    obtain ⟨yW,yRow⟩ := Finset.mem_filter.mp hy
    exact mixed_unique (reverse M) long clique avoid (out _ xW) (out _ yW)
      (fresh_reverse M (off _ xW)) (fresh_reverse M (off _ yW)) (reverse_mixed M long xRow)
      (reverse_mixed M long yRow)
  have point (z : Fin n) (hz : z∈W) :
      (row G (pathSet M) z).card+(if 0<(attachments G f z).card then 1 else 0) ≤
        3+(if z∈bonus M W then 1 else 0)+(if z∈left then 1 else 0)+(if z∈right then 1 else 0) := by
    rw [row_count]
    have top := at_most_three M long (out _ hz) (off _ hz)
    by_cases live : 0<(attachments G f z).card
    · rw [ite_eq_left live]
      by_cases exactThree : (slots M z).card=3
      · rcases triple M long (out _ hz) (off _ hz) live exactThree with early|late|mixedL|mixedR
        · have present : z∈bonus M W := Finset.mem_filter.mpr ⟨hz,Or.inl early⟩
          rw [ite_eq_left present]
          omega
        · have present : z∈bonus M W := Finset.mem_filter.mpr ⟨hz,Or.inr late⟩
          rw [ite_eq_left present]
          omega
        · have present : z∈left := Finset.mem_filter.mpr ⟨hz,mixedL⟩
          rw [ite_eq_left present]
          omega
        have present : z∈right := Finset.mem_filter.mpr ⟨hz,mixedR⟩
        rw [ite_eq_left present]
        omega
      omega
    rw [ite_eq_right live]
    omega
  have bill := Finset.sum_le_sum (s:=W) point
  have inSet (S : Finset (Fin n)) (included : S⊆W) : W.filter (fun z=>z∈S)=S := by
    ext z
    exact Finset.mem_filter.trans ⟨And.right,fun h=>⟨included h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bill
  rw [←directed_rows] at bill
  rw [inSet (bonus M W) (Finset.filter_subset _ _),inSet left (Finset.filter_subset _ _),
      inSet right (Finset.filter_subset _ _)] at bill
  omega

#print axioms not_marked
#print axioms no_marked_contact
#print axioms paid
end Erdos556External.C13CliqueEightBonusLedger
