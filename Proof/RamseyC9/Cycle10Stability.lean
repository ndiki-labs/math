module
import all RamseyC9.Cycle10Core
import all RamseyC9.StableExterior

namespace RamseyC9

/-- Joined endpoints can use internal vertices of a clique even if
there is no edge between the endpoints themselves. -/
private theorem Graph.path_through_clique {G : Graph n} (core : List (Fin n))
    (hn : core.Nodup) {u v : Fin n} (hne : u ≠ v) (hd : 2 ≤ d) (hm : d < core.length)
    (hlinks : ∀ a ∈ core, ∀ b, b = u ∨ b = v ∨ b ∈ core → a ≠ b → G.Adj a b) :
    ∃ path : G.SimplePath d u v, ∀ i, path.vertex i = u ∨ path.vertex i = v ∨ path.vertex i ∈ core := by
  let pool := core.filter fun x => decide (x ≠ u ∧ x ≠ v)
  have hpool {x} (hx : x ∈ pool) : x ≠ u ∧ x ≠ v := of_decide_eq_true (List.mem_filter.mp hx).2
  have enough : core.length ≤ pool.length + 2 := by
    have sub : core ⊆ u :: v :: pool := by
      intro x h
      by_cases hu : x = u
      · simp [hu]
      by_cases hv : x = v
      · simp [hv]
      · simp [pool, hu, hv, h]
    simpa using hn.length_le_of_subset sub
  let mid := pool.take (d - 1)
  have hmidSize : mid.length = d - 1 := (List.length_take ..).trans (Nat.min_eq_left (by omega))
  let word := u :: (mid ++ [v])
  have hsize : word.length = d + 1 := by simp [word, hmidSize]; omega
  have hword : word.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨(List.Pairwise.filter _ hn).take, by simp, ?_⟩⟩
    · intro hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hpool (List.mem_of_mem_take hu)).1 rfl
      · exact hne (List.mem_singleton.mp hu)
    · intro a ha b hb e
      exact (hpool (List.mem_of_mem_take ha)).2 (e.trans (List.mem_singleton.mp hb))
  let vertex (i : Fin (d + 1)) := word[i.val]'(by omega)
  have inj : Function.Injective vertex := fun i j e => Fin.ext (hword.eq_of_getElem_eq _ _ e)
  have mem (i) : vertex i = u ∨ vertex i = v ∨ vertex i ∈ core := by
    have h : vertex i ∈ word := List.getElem_mem (by omega)
    rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inr (List.mem_filter.mp (List.mem_of_mem_take h)).1)
      · exact Or.inr (Or.inl (List.mem_singleton.mp h))
  have interior (i : Fin (d + 1)) (hzero : 0 < i.val) (hlast : i.val < d) : vertex i ∈ core := by
    have hi : i.val - 1 < mid.length := by omega
    have hval : vertex i = mid[i.val - 1]'hi := by
      calc
        vertex i = inList word ⟨(i.val - 1) + 1, by omega⟩ := by
          change inList word (⟨i.val, by omega⟩ : Fin word.length) = _
          apply congrArg (inList word)
          apply Fin.ext
          change i.val = (i.val - 1) + 1
          omega
        _ = _ := ?_
      change word[(i.val - 1) + 1]'(by omega) = _
      simp only [word, List.getElem_cons_succ]
      exact List.getElem_append_left hi
    rw [hval]
    exact (List.mem_filter.mp (List.mem_of_mem_take (List.getElem_mem hi))).1
  refine ⟨⟨vertex, inj, rfl, ?_, ?_⟩, mem⟩
  · calc
      vertex (Fin.last d) = inList word ⟨mid.length + 1, by omega⟩ := by
        change inList word (⟨d, by omega⟩ : Fin word.length) = _
        apply congrArg (inList word)
        apply Fin.ext
        change d = mid.length + 1
        omega
      _ = _ := ?_
    change word[mid.length + 1]'(by omega) = v
    simp only [word, List.getElem_cons_succ]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  · intro i
    have ne : vertex i.castSucc ≠ vertex i.succ := by
      intro h
      have he := congrArg Fin.val (inj h)
      simp at he
    by_cases hi : i.val = 0
    · exact G.symmetric (hlinks _ (interior i.succ (by simp) (by change i.val + 1 < d; omega))
        _ (mem i.castSucc) ne.symm)
    · exact hlinks _ (interior i.castSucc (Nat.pos_of_ne_zero hi) i.isLt) _ (mem i.succ) ne

/-- A complete bipartite cut with five vertices on one side and four
on the other forbids an internal edge on the five-vertex side. -/
private theorem Graph.no_internal_edge_of_complete_cut {G : Graph n} (hG : ¬ G.ContainsC9)
    (L R : List (Fin n)) (hL : L.Nodup) (hR : R.Nodup)
    (lSize : 5 ≤ L.length) (rSize : 4 ≤ R.length)
    (cross : ∀ u ∈ L, ∀ v ∈ R, G.Adj u v)
    (u v : Fin n) (hu : u ∈ L) (hv : v ∈ L) : ¬ G.Adj u v := by
  intro edge
  obtain ⟨i, hi, hui⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp hv
  let a : Fin L.length := ⟨i, hi⟩
  let b : Fin L.length := ⟨j, hj⟩
  have ea : inList L a = u := hui
  have eb : inList L b = v := hvj
  have hne : a ≠ b := fun e => G.loopless v
    ((ea.symm.trans ((congrArg (inList L) e).trans eb)) ▸ edge)
  let complete : Graph L.length := ⟨(· ≠ ·), Ne.symm, fun _ he => he rfl⟩
  obtain ⟨order, _⟩ := complete.clique_paths id (fun _ _ e => e) (fun _ _ e => e) a b hne
    (show 0 < 4 by decide) (by omega)
  let left := inList L ∘ order.vertex
  let rIndex (i : Fin 4) : Fin R.length := ⟨i.val, by omega⟩
  let right := inList R ∘ rIndex
  have hleft (i : Fin 5) : left i ∈ L := inList_mem L _
  have hright (i : Fin 4) : right i ∈ R := inList_mem R _
  let path := G.alternatingPath left right
    (fun _ _ h => order.injective (inList_injective L hL h))
    (fun _ _ h => Fin.ext (congrArg (fun x : Fin R.length => x.val) (inList_injective R hR h)))
    (fun i j e => G.loopless _ (e ▸ cross _ (hleft i) _ (hright j)))
    (fun i => cross _ (hleft i.castSucc) _ (hright i))
    (fun i => G.symmetric (cross _ (hleft i.succ) _ (hright i)))
  have first : left 0 = u := (congrArg (inList L) order.first).trans hui
  have last : left (Fin.last 4) = v := (congrArg (inList L) order.last).trans hvj
  apply hG (G.containsC9_of_eight_path path ?_)
  rw [first, last]
  exact G.symmetric edge

private theorem opposite_bool : ∀ a b : Bool, a ≠ b → a = !b := by decide
private theorem equal_bool_of_no_opposite : ∀ a b : Bool, a ≠ !b → a = b := by decide

/-- The colours of the original cut determine the assignment of every
vertex. Each side sees its original core in the clique colour. Any
cross edges in that colour are incident with a single vertex. -/
private theorem TwoCliqueSplit.has_partition_with_star {paint : TwoColouring n}
    (S : TwoCliqueSplit paint 4 5) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticC9) (hq : ∀ i, paint S.outside (S.left i) = S.colour) :
    ∃ (side : Fin n → Bool) (centre : Fin n),
      (∀ i, side (S.left i) = true) ∧ side S.outside = true ∧
      (∀ j, side (S.right j) = false) ∧
      ∀ u v, side u = true → side v = false → u ≠ centre → v ≠ centre →
        paint u v = !S.colour := by
  classical
  let B := paint.graph hsym S.colour
  have hB : ¬ B.ContainsC9 := fun he => havoid (paint.monochromatic_of_cycle hsym S.colour he)
  let side (v : Fin n) := decide (∀ i, v = S.left i ∨ paint v (S.left i) = S.colour)
  have leftCore (i : Fin 4) : side (S.left i) = true := by
    apply decide_eq_true
    intro j
    by_cases h : i = j
    · exact Or.inl (congrArg S.left h)
    · exact Or.inr (S.left_clique i j h)
  have leftQ : side S.outside = true := decide_eq_true (fun i => Or.inr (hq i))
  have rightCore (j : Fin 5) : side (S.right j) = false := by
    apply decide_eq_false
    intro he
    rcases he 0 with e | e
    · exact S.disjoint 0 j e.symm
    · have hn : ∀ c : Bool, (!c) ≠ c := by decide
      exact hn S.colour ((S.cross 0 j).symm.trans ((hsym _ _).trans e))
  have leftLink {v} (hv : side v = true) (i) (hne : v ≠ S.left i) : paint v (S.left i) = S.colour :=
    ((of_decide_eq_true hv : ∀ i, v = S.left i ∨ paint v (S.left i) = S.colour) i).resolve_left hne
  have rightLink {v} (hv : side v = false) (j) (hne : v ≠ S.right j) : paint v (S.right j) = S.colour := by
    by_cases h : ∃ k, S.right k = v
    · obtain ⟨k, rfl⟩ := h
      exact S.right_clique k j (fun he => hne (congrArg S.right he))
    have fresh (i) : S.left i ≠ v := fun he => by rw [← he, leftCore i] at hv; contradiction
    rcases S.outside_blue_to_one_side hsym havoid v fresh (fun k he => h ⟨k, he⟩) with hl | hr
    · have he : side v = true := decide_eq_true (fun i => Or.inr (hl i))
      rw [he] at hv
      contradiction
    · exact hr j
  let left := (List.finRange 4).map S.left
  let right := (List.finRange 5).map S.right
  have leftInj : left.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 4).imp (fun h he => h (S.left_injective he)))
  have rightInj : right.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 5).imp (fun h he => h (S.right_injective he)))
  have leftSize : left.length = 4 := by simp [left]
  have rightSize : right.length = 5 := by simp [right]
  have leftPath {u v} (hu : side u = true) (hv : side v = true) (hne : u ≠ v) :
      ∃ path : B.SimplePath 3 u v, ∀ i, side (path.vertex i) = true := by
    obtain ⟨path, hmem⟩ := B.path_through_clique left leftInj hne (by decide : 2 ≤ 3) (by omega)
      (fun a ha b hb he => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        apply B.symmetric
        refine ⟨he.symm, leftLink ?_ i he.symm⟩
        rcases hb with rfl | rfl | hb
        · exact hu
        · exact hv
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
          exact leftCore j)
    refine ⟨path, fun i => ?_⟩
    rcases hmem i with h | h | h
    · rw [h]; exact hu
    · rw [h]; exact hv
    · obtain ⟨j, _, he⟩ := List.mem_map.mp h
      rw [← he]; exact leftCore j
  have rightPath {u v} (hu : side u = false) (hv : side v = false) (hne : u ≠ v) :
      ∃ path : B.SimplePath 4 u v, ∀ i, side (path.vertex i) = false := by
    obtain ⟨path, hmem⟩ := B.path_through_clique right rightInj hne (by decide : 2 ≤ 4) (by omega)
      (fun a ha b hb he => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        apply B.symmetric
        refine ⟨he.symm, rightLink ?_ i he.symm⟩
        rcases hb with rfl | rfl | hb
        · exact hu
        · exact hv
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
          exact rightCore j)
    refine ⟨path, fun i => ?_⟩
    rcases hmem i with h | h | h
    · rw [h]; exact hu
    · rw [h]; exact hv
    · obtain ⟨j, _, he⟩ := List.mem_map.mp h
      rw [← he]; exact rightCore j
  let cross (u v : Fin n) := side u = true ∧ side v = false ∧ B.Adj u v
  have incident (i j k l) (e : cross i j) (e' : cross k l) : i = k ∨ j = l := by
    by_cases hi : i = k
    · exact Or.inl hi
    by_cases hj : j = l
    · exact Or.inr hj
    obtain ⟨p, hp⟩ := leftPath e.1 e'.1 hi
    obtain ⟨q, hq⟩ := rightPath e'.2.1 e.2.1 (Ne.symm hj)
    have noOverlap (s t) (he : p.vertex s = q.vertex t) : False := by
      have heq := hp s
      rw [he, hq t] at heq
      contradiction
    exact False.elim (hB (B.containsC9_of_cross_paths p q noOverlap e.2.2 e'.2.2))
  rcases star_of_incident S.outside incident with ⟨centre, hstar⟩ | ⟨centre, hstar⟩
  · refine ⟨side, centre, leftCore, leftQ, rightCore, fun u v hu hv huc _ => ?_⟩
    exact opposite_bool _ _ (fun hc =>
      huc (hstar u v ⟨hu, hv, fun he => by rw [he, hv] at hu; contradiction, hc⟩))
  · refine ⟨side, centre, leftCore, leftQ, rightCore, fun u v hu hv _ hvc => ?_⟩
    exact opposite_bool _ _ (fun hc =>
      hvc (hstar u v ⟨hu, hv, fun he => by rw [he, hv] at hu; contradiction, hc⟩))

private theorem size_of_side {core part : List (Fin n)} (centre : Fin n)
    (hn : core.Nodup) (hs : core.length = 5) (hpart : part.Nodup)
    (hcover : core ⊆ centre :: part) :
    4 ≤ part.length ∧ (part.length < 5 → part ⊆ core) := by
  have hlen := hn.length_le_of_subset hcover
  simp only [List.length_cons] at hlen
  refine ⟨by omega, ?_⟩
  intro hsmall u hu
  apply Classical.byContradiction
  intro he
  have cover' : core ⊆ centre :: part.erase u := by
    intro v hv
    rcases List.mem_cons.mp (hcover hv) with h | h
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (hpart.mem_erase_iff.mpr ⟨fun hvu => he (hvu ▸ hv), h⟩))
  have bound := hn.length_le_of_subset cover'
  simp only [List.length_cons] at bound
  rw [List.length_erase, ite_eq_left hu] at bound
  omega

/-- Stability in the form used by the finite-order reductions. One
vertex may be deleted and the remaining sides are complete in the
same colour, with a complete cut in the opposite colour. -/
def TwoColouring.HasCleanSplit (paint : TwoColouring n) : Prop :=
  ∃ (a b : Nat), 4 ≤ a ∧ a ≤ b ∧ b ≤ 8 ∧ a + b + 1 = n ∧ Nonempty (TwoCliqueSplit paint a b)

theorem two_colour_clean_split_of_core (hn : 13 ≤ n) (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticC9)
    (S : TwoCliqueSplit paint 4 5) (hq : ∀ i, paint S.outside (S.left i) = S.colour) :
    paint.HasCleanSplit := by
  classical
  obtain ⟨side, centre, leftCore, leftQ, rightCore, cross⟩ := S.has_partition_with_star hsym havoid hq
  let B := paint.graph hsym S.colour
  let G := paint.graph hsym (!S.colour)
  have hB : ¬ B.ContainsC9 := fun he => havoid (paint.monochromatic_of_cycle hsym S.colour he)
  have hG : ¬ G.ContainsC9 := fun he => havoid (paint.monochromatic_of_cycle hsym (!S.colour) he)
  let remaining := (List.finRange n).erase centre
  let L := remaining.filter side
  let R := remaining.filter fun v => !side v
  have remNodup : remaining.Nodup := (List.nodup_finRange n).erase _
  have leftNodup : L.Nodup := List.Pairwise.filter _ remNodup
  have rightNodup : R.Nodup := List.Pairwise.filter _ remNodup
  have leftMem (u : Fin n) : u ∈ L ↔ u ≠ centre ∧ side u = true := by
    simp [L, remaining, (List.nodup_finRange n).mem_erase_iff]
  have rightMem (u : Fin n) : u ∈ R ↔ u ≠ centre ∧ side u = false := by
    simp [R, remaining, (List.nodup_finRange n).mem_erase_iff]
  have total : L.length + R.length + 1 = n := by
    have split := List.length_eq_countP_add_countP side (l := remaining)
    have nrem : remaining.length = n - 1 := by
      simp [remaining]
    simp only [List.countP_eq_length_filter, decide_not, Bool.decide_coe] at split
    change remaining.length = L.length + R.length at split
    omega
  have disj {u v} (hu : u ∈ L) (hv : v ∈ R) : u ≠ v := by
    intro he
    have h := (leftMem u).mp hu
    rw [he, ((rightMem v).mp hv).2] at h
    exact Bool.noConfusion h.2
  have greenCut (u) (hu : u ∈ L) (v) (hv : v ∈ R) : G.Adj u v :=
    ⟨disj hu hv, cross u v ((leftMem u).mp hu).2 ((rightMem v).mp hv).2
      ((leftMem u).mp hu).1 ((rightMem v).mp hv).1⟩
  let A := S.outside :: (List.finRange 4).map S.left
  let D := (List.finRange 5).map S.right
  have A_nodup : A.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.pairwise_map.mpr
      ((List.nodup_finRange 4).imp (fun h he => h (S.left_injective he)))⟩
    intro h
    obtain ⟨i, _, he⟩ := List.mem_map.mp h
    exact S.left_fresh i he
  have D_nodup : D.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 5).imp (fun h he => h (S.right_injective he)))
  have A_cover : A ⊆ centre :: L := by
    intro u hu
    by_cases hc : u = centre
    · exact List.mem_cons.mpr (Or.inl hc)
    apply List.mem_cons.mpr (Or.inr ((leftMem u).mpr ⟨hc, ?_⟩))
    rcases List.mem_cons.mp hu with h | h
    · rwa [h]
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact leftCore i
  have D_cover : D ⊆ centre :: R := by
    intro u hu
    by_cases hc : u = centre
    · exact List.mem_cons.mpr (Or.inl hc)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
    exact List.mem_cons.mpr (Or.inr ((rightMem _).mpr ⟨hc, rightCore j⟩))
  have leftSize := size_of_side centre A_nodup (by simp [A]) leftNodup A_cover
  have rightSize := size_of_side centre D_nodup (by simp [D]) rightNodup D_cover
  have A_clique (u) (hu : u ∈ A) (v) (hv : v ∈ A) (hne : u ≠ v) : B.Adj u v := by
    refine ⟨hne, ?_⟩
    rcases List.mem_cons.mp hu with he | hu <;> rcases List.mem_cons.mp hv with he' | hv
    · exact False.elim (hne (he.trans he'.symm))
    · obtain ⟨j, _, h⟩ := List.mem_map.mp hv
      rw [he, ← h]
      exact hq j
    · obtain ⟨i, _, h⟩ := List.mem_map.mp hu
      rw [← h, he', hsym]
      exact hq i
    · obtain ⟨i, _, h⟩ := List.mem_map.mp hu
      obtain ⟨j, _, h'⟩ := List.mem_map.mp hv
      rw [← h, ← h']
      exact S.left_clique i j (fun e => hne (h.symm.trans ((congrArg S.left e).trans h')))
  have D_clique (u) (hu : u ∈ D) (v) (hv : v ∈ D) (hne : u ≠ v) : B.Adj u v := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨hne, S.right_clique i j (fun e => hne (congrArg S.right e))⟩
  have cliqueSide (part other core : List (Fin n))
      (hp : part.Nodup) (ho : other.Nodup) (hsize : 4 ≤ other.length)
      (hsmall : part.length < 5 → part ⊆ core)
      (hcore : ∀ u ∈ core, ∀ v ∈ core, u ≠ v → B.Adj u v)
      (htogether : ∀ u ∈ part, ∀ v ∈ other, G.Adj u v) :
      ∀ u ∈ part, ∀ v ∈ part, u ≠ v → B.Adj u v := by
    intro u hu v hv hne
    by_cases h : 5 ≤ part.length
    · exact ⟨hne, equal_bool_of_no_opposite _ _ (fun he =>
        G.no_internal_edge_of_complete_cut hG part other hp ho h hsize htogether u v hu hv ⟨hne, he⟩)⟩
    · exact hcore u (hsmall (by omega) hu) v (hsmall (by omega) hv) hne
  have blueL := cliqueSide L R A leftNodup rightNodup rightSize.1 leftSize.2 A_clique greenCut
  have blueR := cliqueSide R L D rightNodup leftNodup leftSize.1 rightSize.2 D_clique
    (fun u hu v hv => G.symmetric (greenCut v hv u hu))
  have l8 : L.length ≤ 8 := by
    by_cases h : 9 ≤ L.length
    · exact False.elim (hB (B.containsC9_of_clique_list L leftNodup h blueL))
    · omega
  have r8 : R.length ≤ 8 := by
    by_cases h : 9 ≤ R.length
    · exact False.elim (hB (B.containsC9_of_clique_list R rightNodup h blueR))
    · omega
  have witnesses : TwoCliqueSplit paint L.length R.length :=
    ⟨S.colour, inList L, inList R, inList_injective L leftNodup, inList_injective R rightNodup,
      fun i j => disj (inList_mem L i) (inList_mem R j), centre,
      fun i => ((leftMem _).mp (inList_mem L i)).1, fun j => ((rightMem _).mp (inList_mem R j)).1,
      fun i j he => (blueL _ (inList_mem L i) _ (inList_mem L j)
        (fun h => he (inList_injective L leftNodup h))).2,
      fun i j he => (blueR _ (inList_mem R i) _ (inList_mem R j)
        (fun h => he (inList_injective R rightNodup h))).2,
      fun i j => (greenCut _ (inList_mem L i) _ (inList_mem R j)).2⟩
  by_cases h : L.length ≤ R.length
  · exact ⟨_, _, leftSize.1, h, r8, total, ⟨witnesses⟩⟩
  · refine ⟨_, _, rightSize.1, by omega, l8, by omega, ⟨?_⟩⟩
    exact ⟨witnesses.colour, witnesses.right, witnesses.left, witnesses.right_injective,
      witnesses.left_injective, fun i j => (witnesses.disjoint j i).symm, witnesses.outside,
      witnesses.right_fresh, witnesses.left_fresh, witnesses.right_clique, witnesses.left_clique,
      fun i j => (hsym _ _).trans (witnesses.cross j i)⟩

/-- The single order-thirteen mixed-cycle input implies clean splits
for every larger symmetric two-colouring without a 9-cycle. -/
theorem two_colour_clean_split_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) (hn : 13 ≤ n)
    (paint : TwoColouring n) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticC9) : paint.HasCleanSplit := by
  obtain ⟨S, hq⟩ := complete_cut_of_cycle10_ramsey13 ramsey hn paint hsym havoid
  exact two_colour_clean_split_of_core hn paint hsym havoid S hq

/-- The mixed-cycle input recovers the two blue cliques on a stable
of size thirteen, including the vertex deleted by the clean split. -/
theorem two_colour_clique_partition13_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13)
    (paint : TwoColouring 13) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticC9) :
    ∃ (a b : Nat) (blue : Bool) (A : Fin a → Fin 13) (D : Fin b → Fin 13),
      ((a = 5 ∧ b = 8) ∨ (a = 6 ∧ b = 7)) ∧
      Function.Injective A ∧ Function.Injective D ∧ (∀ i j, A i ≠ D j) ∧
      (∀ i j, i ≠ j → paint (A i) (A j) = blue) ∧
      (∀ i j, i ≠ j → paint (D i) (D j) = blue) := by
  classical
  obtain ⟨a, b, ha, hab, hb, total, ⟨S⟩⟩ :=
    two_colour_clean_split_of_cycle10_ramsey13 ramsey (by decide) paint hsym havoid
  let B := paint.graph hsym S.colour
  have hnB : ¬ B.ContainsC9 := fun he => havoid (paint.monochromatic_of_cycle hsym S.colour he)
  have joins : (∀ i, paint S.outside (S.left i) = S.colour) ∨
      (∀ j, paint S.outside (S.right j) = S.colour) := by
    by_cases h : ∃ i, paint S.outside (S.left i) ≠ S.colour
    · obtain ⟨i, hi⟩ := h
      refine Or.inr fun j => Classical.byContradiction fun hj => ?_
      obtain ⟨left, hl, hleft⟩ := choose_indices (s := 3) [i] (by simp; omega)
      obtain ⟨right, hr, hright⟩ := choose_indices (s := 4) [j] (by simp; omega)
      let l : Fin 4 → Fin a := Fin.lastCases i left
      let r : Fin 5 → Fin b := Fin.lastCases j right
      have hL : Function.Injective l := injective_lastCases _ hl (fun k => by simpa using hleft k)
      have hR : Function.Injective r := injective_lastCases _ hr (fun k => by simpa using hright k)
      let smaller : TwoCliqueSplit paint 4 5 :=
        ⟨S.colour, S.left ∘ l, S.right ∘ r, S.left_injective.comp hL, S.right_injective.comp hR,
          fun u v => S.disjoint (l u) (r v), S.outside,
          fun u => S.left_fresh (l u), fun v => S.right_fresh (r v),
          fun u v hv => S.left_clique (l u) (l v) (fun e => hv (hL e)),
          fun u v hv => S.right_clique (r u) (r v) (fun e => hv (hR e)),
          fun u v => S.cross (l u) (r v)⟩
      rcases smaller.outside_blue_to_one_side hsym havoid S.outside smaller.left_fresh smaller.right_fresh
        with h | h
      · exact hi (by simpa only [smaller, Function.comp_apply, l, Fin.lastCases_last] using h (Fin.last 3))
      · exact hj (by simpa only [smaller, Function.comp_apply, r, Fin.lastCases_last] using h (Fin.last 4))
    · exact Or.inl fun i => Classical.byContradiction fun hi => h ⟨i, hi⟩
  have cliqueSize {r : Nat} (f : Fin r → Fin 13) (inj : Function.Injective f)
      (hclique : ∀ i j, i ≠ j → paint (f i) (f j) = S.colour) : r ≤ 8 := by
    apply Classical.byContradiction
    intro h
    let xs := (List.finRange r).map f
    apply hnB
    refine B.containsC9_of_clique_list xs (List.pairwise_map.mpr
      ((List.nodup_finRange r).imp (fun h he => h (inj he)))) (by simp [xs]; omega) ?_
    intro u hu v hv he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨he, hclique _ _ (fun h => he (congrArg f h))⟩
  have addClique {r : Nat} (f : Fin r → Fin 13)
      (clique : ∀ i j, i ≠ j → paint (f i) (f j) = S.colour)
      (hjoin : ∀ i, paint S.outside (f i) = S.colour) :
      ∀ (i j : Fin (r+1)), i ≠ j → paint (Fin.lastCases S.outside f i)
        (Fin.lastCases S.outside f j) = S.colour := by
    intro i j he
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact False.elim (he rfl)
    · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hjoin _
    · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc, hsym] using hjoin _
    · simp only [Fin.lastCases_castSucc]
      exact clique _ _ (fun e => he (congrArg Fin.castSucc e))
  have finish {r s : Nat} (f : Fin r → Fin 13) (g : Fin s → Fin 13)
      (hf : Function.Injective f) (hg : Function.Injective g) (hdisj : ∀ i j, f i ≠ g j)
      (total : r + s = 13)
      (cf : ∀ i j, i ≠ j → paint (f i) (f j) = S.colour)
      (cg : ∀ i j, i ≠ j → paint (g i) (g j) = S.colour) :
    ∃ (a b : Nat) (blue : Bool) (A : Fin a → Fin 13) (D : Fin b → Fin 13),
      ((a = 5 ∧ b = 8) ∨ (a = 6 ∧ b = 7)) ∧
      Function.Injective A ∧ Function.Injective D ∧ (∀ i j, A i ≠ D j) ∧
      (∀ i j, i ≠ j → paint (A i) (A j) = blue) ∧
      (∀ i j, i ≠ j → paint (D i) (D j) = blue) := by
    have r8 := cliqueSize f hf cf
    have s8 := cliqueSize g hg cg
    by_cases he : r ≤ s
    · exact ⟨r, s, S.colour, f, g, by omega, hf, hg, hdisj, cf, cg⟩
    · exact ⟨s, r, S.colour, g, f, by omega, hg, hf, fun j i => (hdisj i j).symm, cg, cf⟩
  rcases joins with h | h
  · let A : Fin (a+1) → Fin 13 := Fin.lastCases S.outside S.left
    have hA : Function.Injective A := injective_lastCases S.outside S.left_injective S.left_fresh
    refine finish A S.right hA S.right_injective ?_ (by omega)
      (addClique S.left S.left_clique h) S.right_clique
    intro i j
    induction i using Fin.lastCases
    · simpa only [A, Fin.lastCases_last] using (S.right_fresh j).symm
    · simpa only [A, Fin.lastCases_castSucc] using S.disjoint _ j
  · let D : Fin (b+1) → Fin 13 := Fin.lastCases S.outside S.right
    have hD : Function.Injective D := injective_lastCases S.outside S.right_injective S.right_fresh
    refine finish S.left D S.left_injective hD ?_ (by omega)
      S.left_clique (addClique S.right S.right_clique h)
    intro i j
    induction j using Fin.lastCases
    · simpa only [D, Fin.lastCases_last] using S.left_fresh i
    · simpa only [D, Fin.lastCases_castSucc] using S.disjoint i _

/-- The bicolour reduction applied to an identified stable in the
original 33-vertex colouring. The five-by-eight case is covered by the
first six models. The other case retains the full six-by-seven cut. -/
theorem stable13_model_or_six_seven_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13)
    (colour : EdgeColouring 33) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (stable : Fin 13 → Fin 33) (hstable : Function.Injective stable)
    (hind : ∀ i j, ¬ (colourGraph colour hsym red).Adj (stable i) (stable j)) :
    ∃ blue green : Fin 3, blue ≠ red ∧ green ≠ red ∧ blue ≠ green ∧
      ((∃ M : Stable13Model colour blue green, M.model.val < 6 ∧
        ∀ v, (∃ i, M.vertex i = v) ↔ ∃ i, stable i = v) ∨
       (∃ (A : Fin 6 → Fin 33) (D : Fin 7 → Fin 33), Function.Injective A ∧ Function.Injective D ∧
        (∀ i j, A i ≠ D j) ∧
        (∀ i j, i ≠ j → colour (A i) (A j) = blue) ∧
        (∀ i j, i ≠ j → colour (D i) (D j) = blue) ∧
        (∀ i j, colour (A i) (D j) = blue ∨ colour (A i) (D j) = green) ∧
        ∀ v, ((∃ i, A i = v) ∨ (∃ j, D j = v)) ↔ ∃ i, stable i = v)) := by
  obtain ⟨T, hT⟩ := stable_two_colouring_on colour hsym havoid red stable hstable hind
  obtain ⟨a, b, c, A, D, orders, hA, hD, hAD, blueA, blueD⟩ :=
    two_colour_clique_partition13_of_cycle10_ramsey13 ramsey T.paint T.symmetric T.no_cycle
  have htot : a + b = 13 := by rcases orders with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  let union := (List.finRange a).map A ++ (List.finRange b).map D
  have contained (i : Fin 13) : (∃ j, A j = i) ∨ ∃ j, D j = i := by
    have nd : union.Nodup := List.nodup_append.mpr ⟨
      List.pairwise_map.mpr ((List.nodup_finRange a).imp (fun h he => h (hA he))),
      List.pairwise_map.mpr ((List.nodup_finRange b).imp (fun h he => h (hD he))), by
        intro u hu v hv
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
        exact hAD j k⟩
    have hi : i ∈ union := by
      apply Classical.byContradiction
      intro h
      have sub : union ⊆ (List.finRange 13).erase i := fun u hu =>
        ((List.nodup_finRange 13).mem_erase_iff).mpr ⟨fun he => h (he ▸ hu), List.mem_finRange u⟩
      have bound := nd.length_le_of_subset sub
      have size : union.length = 13 := by simp [union, htot]
      simp [size] at bound
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨j, _, e⟩ := List.mem_map.mp hi
      exact Or.inl ⟨j, e⟩
    · obtain ⟨j, _, e⟩ := List.mem_map.mp hi
      exact Or.inr ⟨j, e⟩
  have cover (v : Fin 33) :
      ((∃ i, stable (A i) = v) ∨ (∃ j, stable (D j) = v)) ↔ ∃ i, stable i = v := by
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨A i, hi⟩
      · exact ⟨D j, hj⟩
    · rintro ⟨i, rfl⟩
      rcases contained i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
  let blue := T.colours c
  let green := T.colours (!c)
  have hc : c ≠ !c := by cases c <;> decide
  have cA (i j) (hne : i ≠ j) : colour (stable (A i)) (stable (A j)) = blue := by
    rw [← hT]
    exact (T.edge _ _ (fun h => hne (hA h))).trans (congrArg T.colours (blueA i j hne))
  have cD (i j) (hne : i ≠ j) : colour (stable (D i)) (stable (D j)) = blue := by
    rw [← hT]
    exact (T.edge _ _ (fun h => hne (hD h))).trans (congrArg T.colours (blueD i j hne))
  have cut (i j) : colour (stable (A i)) (stable (D j)) = blue ∨
      colour (stable (A i)) (stable (D j)) = green := by
    rw [← hT, T.edge _ _ (hAD i j)]
    have hb : ∀ x y : Bool, x = y ∨ x = !y := by decide
    exact (hb (T.paint (A i) (D j)) c).elim
      (fun h => Or.inl (congrArg T.colours h)) (fun h => Or.inr (congrArg T.colours h))
  have disj (i j) : stable (A i) ≠ stable (D j) := fun h => hAD i j (hstable h)
  refine ⟨blue, green, T.not_red _, T.not_red _, fun h => hc (T.colours_injective h), ?_⟩
  rcases orders with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨M, hm, he⟩ := stable13_model_of_five_eight colour hsym havoid blue green
      (stable ∘ A) (stable ∘ D) (hstable.comp hA) (hstable.comp hD) disj cA cD cut
    exact Or.inl ⟨M, hm, fun v => (he v).trans (cover v)⟩
  · exact Or.inr ⟨stable ∘ A, stable ∘ D, hstable.comp hA, hstable.comp hD, disj, cA, cD, cut, cover⟩

theorem stable_split14_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) : StableSplit14 := by
  intro paint hsym havoid
  obtain ⟨a, b, _, hab, hb, total, S⟩ :=
    two_colour_clean_split_of_cycle10_ramsey13 ramsey (by decide) paint hsym havoid
  by_cases h : b = 8
  · have ha : a = 5 := by omega
    subst a
    subst b
    exact Or.inl S
  · have ha : a = 6 := by omega
    have hbb : b = 7 := by omega
    subst a
    subst b
    exact Or.inr S

theorem stable_split15_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) : StableSplit15 := by
  intro paint hsym havoid
  obtain ⟨a, b, _, hab, hb, total, S⟩ :=
    two_colour_clean_split_of_cycle10_ramsey13 ramsey (by decide) paint hsym havoid
  by_cases h : b = 8
  · have ha : a = 6 := by omega
    subst a
    subst b
    exact Or.inr S
  · have ha : a = 7 := by omega
    have hbb : b = 7 := by omega
    subst a
    subst b
    exact Or.inl S

theorem stable_split16_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) (paint : TwoColouring 16)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticC9) :
    Nonempty (TwoCliqueSplit paint 7 8) := by
  obtain ⟨a, b, _, hab, hb, total, S⟩ :=
    two_colour_clean_split_of_cycle10_ramsey13 ramsey (by decide) paint hsym havoid
  have ha : a = 7 := by omega
  have hbb : b = 8 := by omega
  subst a
  subst b
  exact S

theorem stable_split17_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) : StableSplit17 := by
  intro paint hsym havoid
  obtain ⟨a, b, _, hab, hb, total, S⟩ :=
    two_colour_clean_split_of_cycle10_ramsey13 ramsey (by decide) paint hsym havoid
  have ha : a = 8 := by omega
  have hbb : b = 8 := by omega
  subst a
  subst b
  exact S

theorem two_colour_ramsey17_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) (paint : TwoColouring 17)
    (hsym : ∀ u v, paint u v = paint v u) : paint.MonochromaticC9 :=
  two_colour_ramsey17_of_stability (stable_split17_of_cycle10_ramsey13 ramsey) paint hsym

/-- Composing with answer-4 removes both stability assumptions used
there in favour of the single mixed-cycle input. -/
theorem no_independent_fifteen_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) (paint : EdgeColouring 33)
    (hsym : ∀ i j, paint i j = paint j i) (havoid : ¬ MonochromaticC9 paint) (red : Fin 3) :
    ¬ (colourGraph paint hsym red).HasIndependentSet 15 :=
  no_independent_fifteen_of_stability (stable_split15_of_cycle10_ramsey13 ramsey)
    (stable_split17_of_cycle10_ramsey13 ramsey) paint hsym havoid red

#print axioms two_colour_clean_split_of_cycle10_ramsey13
#print axioms two_colour_clique_partition13_of_cycle10_ramsey13
#print axioms stable13_model_or_six_seven_of_cycle10_ramsey13
#print axioms stable_split14_of_cycle10_ramsey13
#print axioms stable_split15_of_cycle10_ramsey13
#print axioms stable_split16_of_cycle10_ramsey13
#print axioms two_colour_ramsey17_of_cycle10_ramsey13
#print axioms no_independent_fifteen_of_cycle10_ramsey13

end RamseyC9
