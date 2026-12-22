module
import all Erdos556External.C6BlockDisjointnessAdjacent
import all Erdos556External.C6HalfStar
import all Erdos556External.PathExtension

/-! Christian Hissibini. The adjacent-endpoint path property for a
clique core with leaves attached to the hub and one other core vertex.
The argument uses the actual specified third vertex. -/
namespace Erdos556External.C6FanEdgePaths

open C6BlockDisjointnessAdjacent SimpleGraph Erdos556.OddWindows Erdos556.IndexedPaths Erdos556Splices
set_option autoImplicit false
universe u

/-- Shared structural data of the two fan types in the block classification. -/
structure Fans {V : Type u} (B : SimpleGraph V) where
  core : Set V
  leaves : Set V
  separate : Disjoint core leaves
  hub : V
  hub_mem : hub ∈ core
  other : leaves → V
  other_mem : ∀ l, other l ∈ core
  other_ne : ∀ l, other l ≠ hub
  central : ∀ {x y}, x ∈ core → y ∈ core → x ≠ y → B.Adj x y
  at_hub : ∀ l : leaves, B.Adj hub l.val
  at_other : ∀ l : leaves, B.Adj (other l) l.val
  cases_adj : ∀ {x y}, B.Adj x y →
    (x ∈ core ∧ y ∈ core) ∨
    (∃ l : leaves, x = l.val ∧ (y = hub ∨ y = other l)) ∨
    (∃ l : leaves, y = l.val ∧ (x = hub ∨ x = other l))

private def Through {V : Type u} (B : SimpleGraph V) (x y z : V) : Prop :=
  ∃ (n : Nat) (p : Path B.Adj (n+1)), n ≤ 4 ∧
    p.vertex ⟨0, by omega⟩ = x ∧ p.vertex ⟨n, by omega⟩ = y ∧ ∃ i, p.vertex i = z

private theorem from_list {V : Type u} {B : SimpleGraph V} {x y z : V} (xs : List V)
    (path : Simple B.Adj xs) (bound : xs.length ≤ 5)
    (head : xs.head? = some x) (last : xs.getLast? = some y) (contains : z ∈ xs) :
    Through B x y z := by
  have positive : 0 < xs.length := by cases xs <;> simp_all
  let n := xs.length-1
  have size : xs.length = n+1 := by dsimp only [n]; omega
  let p := ofList xs path size
  obtain ⟨i, valid, actual⟩ := List.mem_iff_getElem.1 contains
  have endpoint : (⟨n, by omega⟩ : Fin (n+1)) = ⟨n+1-1, by omega⟩ := Fin.ext (by change n=n+1-1;omega)
  refine ⟨n, p, by dsimp only [n]; omega, ofList_first xs path size (by omega) x head, ?_, ?_⟩
  · rw [endpoint]
    exact ofList_last xs path size (by omega) y last
  · exact ⟨⟨i, by omega⟩, actual⟩

private theorem reverse {V : Type u} {B : SimpleGraph V} {x y z : V} (path : Through B x y z) :
    Through B y x z := by
  obtain ⟨n, p, bound, first, last, i, loc⟩ := path
  let q := Erdos556External.PathExtension.reversed (fun _ _ e => e.symm) p
  refine ⟨n, q, bound, ?_, ?_, ⟨n-i.val, by omega⟩, ?_⟩
  · simpa [q, Erdos556External.PathExtension.reversed] using last
  · simpa [q, Erdos556External.PathExtension.reversed] using first
  · change p.vertex ⟨n-(n-i.val), by omega⟩ = z
    have equal : (⟨n-(n-i.val), by omega⟩ : Fin (n+1)) = i := Fin.ext (by change n-(n-i.val)=i.val;omega)
    rwa [equal]

private theorem different_sides {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {v : V} (inside : v ∈ H.core) (leaf : H.leaves) : v ≠ leaf.val := by
  intro same
  exact Set.disjoint_left.1 H.separate inside (same.symm ▸ leaf.property)

private theorem supported {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {x : V} (hx : x ∈ B.support) : x ∈ H.core ∨ x ∈ H.leaves := by
  obtain ⟨y, edge⟩ := (mem_support B).1 hx
  rcases H.cases_adj edge with ⟨first, _⟩ | ⟨l, rfl, _⟩ | ⟨l, _, rfl | rfl⟩
  · exact .inl first
  · exact .inr l.property
  · exact .inl H.hub_mem
  · exact .inl (H.other_mem l)

private theorem core_ends {V : Type u} {B : SimpleGraph V} (H : Fans B)
    {x y z : V} (hx : x ∈ H.core) (hy : y ∈ H.core) (xy : x ≠ y)
    (hz : z ∈ B.support) (zx : z ≠ x) (zy : z ≠ y) : Through B x y z := by
  classical
  rcases supported H hz with central | leaf
  · exact from_list [x,z,y]
      ⟨by simp [List.nodup_cons, zx.symm, zy, xy],
        .cons (H.central hx central zx.symm) (.cons (H.central central hy zy) (.single _))⟩
      (by simp) rfl rfl (by simp)
  let l : H.leaves := ⟨z, leaf⟩
  let a := H.hub
  let b := H.other l
  have ha : a ∈ H.core := H.hub_mem
  have hb : b ∈ H.core := H.other_mem l
  have ab : a ≠ b := (H.other_ne l).symm
  have az : B.Adj a z := H.at_hub l
  have bz : B.Adj b z := H.at_other l
  have startAnchor {u v t : V} (tCore : t ∈ H.core) (ut : u ≠ t) (uv : u ≠ v)
      (uz : B.Adj u z) (vz : B.Adj v z) (vCore : v ∈ H.core) (zt : z ≠ t) :
      Through B u t z := by
    by_cases same : t = v
    · subst t
      exact from_list [u,z,v]
        ⟨by simp [List.nodup_cons, uz.ne, uv, vz.ne'], .cons uz (.cons vz.symm (.single _))⟩
        (by simp) rfl rfl (by simp)
    have vt : v ≠ t := fun h=>same h.symm
    exact from_list [u,z,v,t]
      ⟨by simp [List.nodup_cons, uz.ne, uv, ut, vz.ne', zt, vt],
        .cons uz (.cons vz.symm (.cons (H.central vCore tCore vt) (.single _)))⟩
      (by simp) rfl rfl (by simp)
  by_cases xa : x = a
  · subst x
    exact startAnchor hy xy ab az bz hb zy
  by_cases xb : x = b
  · subst x
    exact startAnchor hy xy ab.symm bz az ha zy
  by_cases ya : y = a
  · subst y
    exact reverse (startAnchor hx xy.symm ab az bz hb zx)
  by_cases yb : y = b
  · subst y
    exact reverse (startAnchor hx xy.symm ab.symm bz az ha zx)
  have ay : a ≠ y := fun h=>ya h.symm
  have by' : b ≠ y := fun h=>yb h.symm
  exact from_list [x,a,z,b,y]
    ⟨by simp [List.nodup_cons, xa, zx.symm, xb, xy, az.ne, ab, ay, bz.ne', zy, by'],
      .cons (H.central hx ha xa) (.cons az (.cons bz.symm (.cons (H.central hb hy by') (.single _))))⟩
    (by simp) rfl rfl (by simp)

private theorem leaf_start {V : Type u} {B : SimpleGraph V} (H : Fans B) (l : H.leaves)
    {y z : V} (target : y = H.hub ∨ y = H.other l) (hz : z ∈ B.support)
    (zl : z ≠ l.val) (zy : z ≠ y) : Through B l.val y z := by
  classical
  let a := H.hub
  let b := H.other l
  have ha : a ∈ H.core := H.hub_mem
  have hb : b ∈ H.core := H.other_mem l
  have ab : a ≠ b := (H.other_ne l).symm
  have al : B.Adj a l.val := H.at_hub l
  have bl : B.Adj b l.val := H.at_other l
  rcases supported H hz with central | leaf
  · have run {u v : V} (hu : u ∈ H.core) (hv : v ∈ H.core) (uv : u ≠ v)
        (lu : B.Adj l.val u) (zv : z ≠ v) : Through B l.val v z := by
      by_cases same : z = u
      · subst z
        exact from_list [l.val,u,v]
          ⟨by simp [List.nodup_cons, lu.ne, (different_sides H hv l).symm, uv],
            .cons lu (.cons (H.central hu hv uv) (.single _))⟩
          (by simp) rfl rfl (by simp)
      have uz : u ≠ z := fun h=>same h.symm
      exact from_list [l.val,u,z,v]
        ⟨by simp [List.nodup_cons, lu.ne, zl.symm, (different_sides H hv l).symm, uz, uv, zv],
          .cons lu (.cons (H.central hu central uz) (.cons (H.central central hv zv) (.single _)))⟩
        (by simp) rfl rfl (by simp)
    rcases target with rfl | rfl
    · exact run hb ha ab.symm bl.symm zy
    · exact run ha hb ab al.symm zy
  let w : H.leaves := ⟨z, leaf⟩
  let c := H.other w
  have hc : c ∈ H.core := H.other_mem w
  have ac : a ≠ c := (H.other_ne w).symm
  have az : B.Adj a z := H.at_hub w
  have cz : B.Adj c z := H.at_other w
  rcases target with rfl | rfl
  · have za : z ≠ a := zy
    have notB : b ≠ z := different_sides H hb w
    by_cases same : b = c
    · have bz : B.Adj b z := same.symm ▸ cz
      exact from_list [l.val,b,z,a]
        ⟨by simp [List.nodup_cons, bl.ne', zl.symm, al.ne', bz.ne, ab.symm, za],
          .cons bl.symm (.cons bz (.cons az.symm (.single _)))⟩
        (by simp) rfl rfl (by simp)
    exact from_list [l.val,b,c,z,a]
      ⟨by simp [List.nodup_cons, bl.ne', (different_sides H hc l).symm, zl.symm, al.ne',
        same, notB, ab.symm, cz.ne, ac.symm, za],
        .cons bl.symm (.cons (H.central hb hc same) (.cons cz (.cons az.symm (.single _))))⟩
      (by simp) rfl rfl (by simp)
  · have zb : z ≠ b := zy
    by_cases same : c = b
    · have bz : B.Adj b z := same ▸ cz
      exact from_list [l.val,a,z,b]
        ⟨by simp [List.nodup_cons, al.ne', zl.symm, bl.ne', az.ne, ab, zb],
          .cons al.symm (.cons az (.cons bz.symm (.single _)))⟩
        (by simp) rfl rfl (by simp)
    exact from_list [l.val,a,z,c,b]
      ⟨by simp [List.nodup_cons, al.ne', zl.symm, (different_sides H hc l).symm, bl.ne',
        az.ne, ac, ab, cz.ne', zb, same],
        .cons al.symm (.cons az (.cons cz.symm (.cons (H.central hc hb same) (.single _))))⟩
      (by simp) rfl rfl (by simp)

/-- The precise adjacent-endpoint property required for disjointness of fan blocks. -/
theorem through_third {V : Type u} {B : SimpleGraph V} (H : Fans B) : AdjacentThroughThird B := by
  intro x y z xy hz zx zy
  rcases H.cases_adj xy with ⟨hx, hy⟩ | ⟨leaf, rfl, target⟩ | ⟨leaf, rfl, target⟩
  · exact core_ends H hx hy xy.ne hz zx zy
  · exact leaf_start H leaf target hz zx zy
  · exact reverse (leaf_start H leaf target hz zy zx)

/-- The same fan description supplies the star cut when the shape is
strongly induced and the core has three or four vertices. -/
theorem retain {V : Type u} [Fintype V] {G B : SimpleGraph V} [DecidableRel B.Adj] (H : Fans B)
    (size : Nat.card H.core = 3 ∨ Nat.card H.core = 4)
    (closed : C6StrongInduction.StronglyInduced G B) :
    ∃ J : SimpleGraph V, J ≤ B ∧ Nat.card B.edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ G → X ⊓ B ≤ J → C6MaximalBicliques.AvoidsShortCyclesOn X B := by
  classical
  let core := H.core.toFinset
  let leaves := H.leaves.toFinset
  let other (l : {v : V // v ∈ leaves}) := H.other ⟨l.val, (Set.mem_toFinset.mp l.property)⟩
  have centre : H.hub ∈ core := by simpa [core] using H.hub_mem
  have separate : Disjoint core leaves := by
    rw [Finset.disjoint_left]
    intro v h l
    exact Set.disjoint_left.1 H.separate (by simpa [core] using h) (by simpa [leaves] using l)
  have sizeOfCore : core.card = 3 ∨ core.card = 4 := by
    simpa only [core, Set.toFinset_card, Nat.card_eq_fintype_card] using size
  have atCore (v : V) (hv : v ∈ core) (away : v ≠ H.hub) : B.Adj H.hub v :=
    H.central H.hub_mem (by simpa [core] using hv) away.symm
  have atLeaves (v : V) (hv : v ∈ leaves) : B.Adj H.hub v :=
    H.at_hub ⟨v, by simpa [leaves] using hv⟩
  have edges (e : Sym2 V) (he : e ∈ B.edgeFinset) :
      (∃ x y : {v : V // v ∈ core}, e = s(x.val,y.val)) ∨
      (∃ l : {v : V // v ∈ leaves}, e = s(H.hub,l.val)) ∨
      (∃ l : {v : V // v ∈ leaves}, e = s(other l,l.val)) := by
    revert he
    refine Sym2.ind (fun x y => ?_) e
    intro he
    have adjacent : B.Adj x y := (mem_edgeSet B).1 (mem_edgeFinset.1 he)
    rcases H.cases_adj adjacent with ⟨hx,hy⟩ | ⟨l,rfl,rfl | rfl⟩ | ⟨l,rfl,rfl | rfl⟩
    · exact .inl ⟨⟨x, by simpa [core] using hx⟩, ⟨y, by simpa [core] using hy⟩, rfl⟩
    · exact .inr (.inl ⟨⟨l.val, (Set.mem_toFinset.mpr l.property)⟩, Sym2.eq_swap⟩)
    · exact .inr (.inr ⟨⟨l.val, (Set.mem_toFinset.mpr l.property)⟩, Sym2.eq_swap⟩)
    · exact .inr (.inl ⟨⟨l.val, (Set.mem_toFinset.mpr l.property)⟩, rfl⟩)
    · exact .inr (.inr ⟨⟨l.val, (Set.mem_toFinset.mpr l.property)⟩, rfl⟩)
  exact C6HalfStar.retain_induced closed H.hub
    (C6HalfStar.fan_degree_budget B H.hub core leaves other centre separate sizeOfCore atCore atLeaves edges)

#check through_third
#check retain
#print axioms through_third
#print axioms retain

end Erdos556External.C6FanEdgePaths
