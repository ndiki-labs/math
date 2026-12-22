module
public meta import Lean.PrivateName
import all C5ExteriorSideCounts

namespace Erdos556External.C5PositiveShoreIndependence

open RamseyC12 C12ShortCircumference C5ArrangeMatching
open C5NeighbourhoodExterior C5NeighbourhoodReserve C5NeighbourhoodBudget C5ExteriorSideCounts
set_option autoImplicit false

macro "shoreCycle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

theorem diameter_two {n : Nat} (G : Graph n) (Z : Finset (Fin n)) (enough : 3 ≤ Z.card)
    (noTriple : ∀ S ⊆ Z, S.card = 3 → ¬ UniqueNeighbour (relation G) S)
    {a b : Fin n} (aZ : a ∈ Z) (bZ : b ∈ Z) (ab : a ≠ b) :
    (relation G).Adj a b ∨
      ∃ c ∈ Z, c ≠ a ∧ c ≠ b ∧ (relation G).Adj a c ∧ (relation G).Adj c b := by
  classical
  let H := relation G
  by_cases edge : H.Adj a b
  · exact Or.inl edge
  have found : ∃ c ∈ Z, c ∉ ({a,b} : Finset (Fin n)) := by
    by_contra! missing
    have short := Finset.card_le_card missing
    rw [Finset.card_pair ab] at short
    omega
  obtain ⟨c, cZ, cAway⟩ := found
  have ca : c ≠ a := fun eq => cAway (by simp [eq])
  have cb : c ≠ b := fun eq => cAway (by simp [eq])
  have cover : ({a,b,c} : Finset (Fin n)) ⊆ Z := by simp [Finset.insert_subset_iff, aZ, bZ, cZ]
  have size : ({a,b,c} : Finset (Fin n)).card = 3 := by simp [ab, ca.symm, cb.symm]
  have force (x y z : Fin n) (xy : ¬ H.Adj x y) (xz : ¬ H.Adj x z) :
      UniqueNeighbour H ({x,y,z} : Finset (Fin n)) := by
    have yx : ¬ H.Adj y x := fun e => xy (H.symmetric e)
    have zx : ¬ H.Adj z x := fun e => xz (H.symmetric e)
    intro u hu r hr s hs ur us
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hr hs
    rcases hu with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      rcases hs with rfl | rfl | rfl <;> simp_all [H.loopless]
  have aLink : H.Adj a c := by
    by_contra! absent
    exact noTriple _ cover size (force a b c edge absent)
  have bLink : H.Adj b c := by
    by_contra! absent
    have moved : ({a,b,c} : Finset (Fin n)) = {b,a,c} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact noTriple _ cover size (moved ▸ force b a c (fun e => edge (H.symmetric e)) absent)
  exact Or.inr ⟨c,cZ,ca,cb,aLink,H.symmetric bLink⟩

theorem positive_independent {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬ G.ContainsCycle 5)
    (enough : 3 ≤ (zeroRows G v).card)
    (noTriple : ∀ S ⊆ zeroRows G v, S.card = 3 → ¬ UniqueNeighbour (relation G) S)
    (two : ∀ x ∈ singleRows G v, 2 ≤ G.degreeIn (zeroRows G v).toList x) :
    ∀ x ∈ exterior G v \ zeroRows G v, ∀ y ∈ exterior G v \ zeroRows G v, ¬ (relation G).Adj x y := by
  classical
  let H := relation G
  let N := near G v
  let Z := zeroRows G v
  let E := exterior G v
  let P := E \ Z
  let M := multiple G v
  let L := singleRows G v
  have outside (x : Fin n) (hx : x ∈ E) : x ∉ N := fun hn =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem hn)
  have rowPos (x : Fin n) (hx : x ∈ P) : (row G v x).Nonempty := by
    by_contra absent
    have empty := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp absent)
    have nt : x ∉ M := fun hm => by
      have many := (Finset.mem_filter.mp hm).2
      omega
    have hxE := (Finset.mem_sdiff.mp hx).1
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxE,nt⟩,empty⟩)
  have nonTripleRow (x : Fin n) (hx : x ∈ P) (y : Fin n) (hy : y ∈ P)
      (xy : H.Adj x y) : x ∈ L := by
    have xE := (Finset.mem_sdiff.mp hx).1
    have yE := (Finset.mem_sdiff.mp hy).1
    have notM : x ∉ M := fun hm => C5ExteriorSingles.nonlink_of_multiple G v avoid hm yE (rowPos y hy) xy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨xE,notM⟩,(Finset.mem_sdiff.mp hx).2⟩
  intro x hx y hy xy
  have xL := nonTripleRow x hx y hy xy
  have yL := nonTripleRow y hy x hx (H.symmetric xy)
  have contacts (r : Fin n) (hr : r ∈ L) : 2 ≤ (Z.filter (fun z => G.adj r z = true)).card := by
    simpa only [C5NeighbourhoodEdges.degree_card] using two r hr
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (Z.filter (fun z => G.adj x z = true)).card
    from Nat.lt_of_lt_of_le (by decide) (contacts x xL))
  have distinct : ∃ b ∈ Z.filter (fun z => G.adj y z = true), b ≠ a := by
    by_contra! all
    have few := Finset.card_le_one.mpr (fun b hb c hc => (all b hb).trans (all c hc).symm)
    have count := contacts y yL
    omega
  obtain ⟨b, hb, ab⟩ := distinct
  obtain ⟨aZ, xa⟩ := Finset.mem_filter.mp ha
  obtain ⟨bZ, yb⟩ := Finset.mem_filter.mp hb
  have xE := (Finset.mem_sdiff.mp hx).1
  have yE := (Finset.mem_sdiff.mp hy).1
  have sep (r z : Fin n) (rP : r ∈ P) (zZ : z ∈ Z) : r ≠ z :=
    fun eq => (Finset.mem_sdiff.mp rP).2 (eq.symm ▸ zZ)
  have xyNe : x ≠ y := fun eq => H.loopless y (eq ▸ xy)
  rcases diameter_two G Z enough noTriple aZ bZ ab.symm with edge | ⟨c, cZ, ca, cb, ac, cbEdge⟩
  · obtain ⟨i, xi⟩ := Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v x xL]; decide)
    obtain ⟨j, yj⟩ := Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v y yL]; decide)
    have eq := C5ExteriorSingles.same_anchor G v avoid xE yE xi yj xy
    have yi := eq.symm ▸ yj
    have iN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp xi).2.1⟩
    have iNe (z : Fin n) (zE : z ∈ E) : i ≠ z := fun h => outside z zE (h ▸ iN)
    exact avoid ((shoreCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
      G i x a b y (H.symmetric (Finset.mem_filter.mp xi).2.2) xa edge (H.symmetric yb)
      (Finset.mem_filter.mp yi).2.2
      (iNe a (zero_subset G v aZ)) (iNe b (zero_subset G v bZ))
      (sep x b hx bZ) xyNe (sep y a hy aZ).symm)
  · exact avoid ((shoreCycle% Erdos556External.C5NeighbourhoodExterior.cycle)
      G x a c b y xa ac cbEdge (H.symmetric yb) (H.symmetric xy)
      (sep x c hx cZ) (sep x b hx bZ) ab.symm (sep y a hy aZ).symm (sep y c hy cZ).symm)

theorem zero_two {n : Nat} (G : Graph n) (v : Fin n)
    (size : (exterior G v \ zeroRows G v).card = 7)
    (noMatching : ∀ U : Finset (Fin n), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (quiet : ∀ x ∈ exterior G v \ zeroRows G v, ∀ y ∈ exterior G v \ zeroRows G v, ¬ (relation G).Adj x y)
    {z : Fin n} (zZero : z ∈ zeroRows G v) :
    2 ≤ G.degreeIn (exterior G v \ zeroRows G v).toList z := by
  classical
  let H := relation G
  let P := exterior G v \ zeroRows G v
  let S := insert z P
  by_contra! few
  have good : UniqueNeighbour H S := by
    intro x hx a ha b hb xa xb
    rcases Finset.mem_insert.mp hx with same | xp
    · have aP : a ∈ P := by
        rcases Finset.mem_insert.mp ha with az | ap
        · exact (H.loopless z (by simpa only [same, az] using xa)).elim
        · exact ap
      have bP : b ∈ P := by
        rcases Finset.mem_insert.mp hb with bz | bp
        · exact (H.loopless z (by simpa only [same, bz] using xb)).elim
        · exact bp
      rw [C5NeighbourhoodEdges.degree_card] at few
      change (P.filter (fun x => G.adj z x = true)).card < 2 at few
      exact Finset.card_le_one.mp (by omega : (P.filter (fun x => G.adj z x = true)).card ≤ 1)
        a (Finset.mem_filter.mpr ⟨aP, same ▸ xa⟩)
        b (Finset.mem_filter.mpr ⟨bP, same ▸ xb⟩)
    · rcases Finset.mem_insert.mp ha with az | ap
      · rcases Finset.mem_insert.mp hb with bz | bp
        · exact az.trans bz.symm
        · exact (quiet x xp b bp xb).elim
      · exact (quiet x xp a ap xa).elim
  have sOuter (x : Fin n) (hx : x ∈ S) : x ∈ exterior G v := by
    rcases Finset.mem_insert.mp hx with equal | xp
    · exact equal.symm ▸ zero_subset G v zZero
    · exact (Finset.mem_sdiff.mp xp).1
  have apart : Disjoint ({v} : Finset (Fin n)) S := by
    refine Finset.disjoint_singleton_left.mpr (fun hv => ?_)
    exact (Finset.mem_sdiff.mp (sOuter v hv)).2 (Finset.mem_insert_self _ _)
  have count : S.card = 8 := by
    have zOff : z ∉ P := fun hp => (Finset.mem_sdiff.mp hp).2 zZero
    change (insert z P).card = 8
    rw [Finset.card_insert_of_notMem zOff, size]
  have vGood := C5ZeroAttachmentReserve.two_vertices H {v} (by simp)
  have join := C5ZeroAttachmentReserve.union_matching H {v} S vGood good (by
    intro x hx y hy edge
    have xv := Finset.mem_singleton.mp hx
    exact (Finset.mem_sdiff.mp (sOuter y hy)).2 (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, xv ▸ edge⟩)))
  exact noMatching _ (by rw [Finset.card_union_of_disjoint apart, Finset.card_singleton, count]) join

end Erdos556External.C5PositiveShoreIndependence

#print axioms Erdos556External.C5PositiveShoreIndependence.positive_independent
#print axioms Erdos556External.C5PositiveShoreIndependence.zero_two
