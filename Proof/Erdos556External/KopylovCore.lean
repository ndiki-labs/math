module
import all Erdos556External.ThresholdSaturation
import all Erdos556.Statement
import Mathlib.Data.Nat.Choose.Basic

/-! Private #556, Christian Hissibini.
Odd-threshold Kopylov core argument, source Kopylov1977 Theorem4 and
Luo arXiv:1701.07472v2 Section2. Reuse the accepted GENERIC path-endpoint
cycle theorem. Necessary private longest-path helpers are threshold ports
from accepted C9 KopylovNine, not accessed by mangled private names.
Named consumer: general odd-threshold Kopylov edge bound, still OPEN.
-/
namespace Erdos556External.KopylovCore
open RamseyC9 ThresholdSaturation
set_option autoImplicit false
variable {n k d : Nat}

private def NonadjacentEnds (G : Graph n) (X Y : List (Fin n)) (x y : Fin n) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ x ≠ y ∧ ¬ G.Adj x y

private theorem longest_nonadjacent_path {G : Graph n} {X Y : List (Fin n)}
    (hsat : Saturated G k) (hne : ∃ x y, NonadjacentEnds G X Y x y) :
    ∃ d x y, ∃ _P : G.SimplePath d x y, NonadjacentEnds G X Y x y ∧ k-1 ≤ d ∧
      ∀ l u v, G.SimplePath l u v → NonadjacentEnds G X Y u v → l ≤ d := by
  obtain ⟨x, y, hx⟩ := hne
  obtain ⟨l, hl, ⟨P⟩⟩ := hsat x y hx.2.2.1 hx.2.2.2
  let p (s : Nat) := ∃ u v, Nonempty (G.SimplePath s u v) ∧ NonadjacentEnds G X Y u v
  obtain ⟨d, hd, hmax⟩ := exists_maximal_nat_of_bound p n ⟨l, x, y, ⟨P⟩, hx⟩ (by
    intro s hs
    obtain ⟨u, v, ⟨Q⟩, _⟩ := hs
    have sub : Q.vertexList ⊆ List.finRange n := fun _ _ => List.mem_finRange _
    have size : s+1 ≤ n := by
      simpa only [Graph.SimplePath.vertexList,List.length_map,List.length_finRange] using
        Q.vertexList_nodup.length_le_of_subset sub
    omega)
  obtain ⟨a, b, ⟨Q⟩, hab⟩ := hd
  exact ⟨d, a, b, Q, hab, Nat.le_trans hl (hmax _ ⟨x, y, ⟨P⟩, hx⟩),
    fun s u v R hR => hmax s ⟨u, v, ⟨R⟩, hR⟩⟩

private theorem end_degree {G : Graph n}
    {X Y : List (Fin n)} {a b : Fin n} (P : G.SimplePath d a b)
    (three : 3 ≤ k) (h₈ : k-1 ≤ d) (hn : Y.Nodup) (havoid : ¬ G.HasCycleAtLeast k)
    (ha : a ∈ X)
    (hmax : ∀ l u v, G.SimplePath l u v → NonadjacentEnds G X Y u v → l ≤ d) :
    G.degreeIn Y b ≤ G.degreeIn P.vertexList b := by
  classical
  let neighbours := Y.filter fun z => decide (G.Adj b z)
  have hn' : neighbours.Nodup := hn.filter _
  unfold Graph.degreeIn
  simp only [List.countP_eq_length_filter]
  apply hn'.length_le_of_subset
  intro z hz
  obtain ⟨hzY, hedge⟩ := List.mem_filter.mp hz
  have hbz := of_decide_eq_true hedge
  refine List.mem_filter.mpr ⟨?_, hedge⟩
  apply Classical.byContradiction
  intro hzP
  have hfresh (i : Fin (d + 1)) : P.vertex i ≠ z := fun he =>
    hzP ((P.mem_vertexList z).mpr ⟨i, he⟩)
  let Q := P.snoc z hfresh hbz
  by_cases hza : G.Adj z a
  · exact havoid ⟨d+2,by omega,Q.vertex,Q.injective,G.cycle_embedding_of_closed_path Q hza⟩
  · have han : a ≠ z := fun h => hfresh 0 (P.first.trans h)
    have hm := hmax _ a z Q ⟨ha, hzY, han, fun h => hza (G.symmetric h)⟩
    omega

private theorem path_degrees {G : Graph n}
    {X Y : List (Fin n)} {a b : Fin n} (P : G.SimplePath d a b)
    (three : 3 ≤ k) (h₈ : k-1 ≤ d) (hX : X.Nodup) (hY : Y.Nodup) (havoid : ¬ G.HasCycleAtLeast k)
    (hend : NonadjacentEnds G X Y a b)
    (hmax : ∀ l u v, G.SimplePath l u v → NonadjacentEnds G X Y u v → l ≤ d) :
    G.degreeIn X a + G.degreeIn Y b ≤ G.degreeIn P.vertexList a + G.degreeIn P.vertexList b := by
  have hB := end_degree P three h₈ hY havoid hend.1 hmax
  have hA := end_degree P.reverse three h₈ hX havoid hend.2.1
    (fun l u v R h => hmax l v u R.reverse ⟨h.2.1, h.1, h.2.2.1.symm,
      fun he => h.2.2.2 (G.symmetric he)⟩)
  have hsub : P.reverse.vertexList ⊆ P.vertexList := by
    intro v hv
    obtain ⟨i, hi⟩ := (P.reverse.mem_vertexList v).mp hv
    exact (P.mem_vertexList v).mpr ⟨i.rev, hi⟩
  exact Nat.add_le_add
    (Nat.le_trans hA (G.degreeIn_le_of_subset P.reverse.vertexList_nodup hsub a)) hB

private theorem dense_nonadjacent_cycle {G : Graph n}
    (three : 3 ≤ k) (hconn : G.IsTwoConnected)
    (hsat : Saturated G k) {X Y : List (Fin n)} (hX : X.Nodup) (hY : Y.Nodup)
    (hne : ∃ x y, NonadjacentEnds G X Y x y)
    (hdense : ∀ x y, NonadjacentEnds G X Y x y → k ≤ G.degreeIn X x + G.degreeIn Y y) :
    G.HasCycleAtLeast k := by
  apply Classical.byContradiction
  intro hno
  obtain ⟨d, a, b, P, hend, h₈, hmax⟩ := longest_nonadjacent_path hsat hne
  have hsum := Nat.le_trans (hdense a b hend)
    (path_degrees P three h₈ hX hY hno hend hmax)
  exact hno (G.cycleAtLeast_of_path_endpoint_degrees hconn P (by omega) (by omega) hsum)

private theorem full_degree (G : Graph n) (X : List (Fin n)) (x : Fin n)
    (h : ∀ y ∈ X, G.Adj x y) : G.degreeIn X x = X.length := by
  classical
  exact List.countP_eq_length.mpr fun y hy => decide_eq_true (h y hy)

private theorem clique_degree (G : Graph n) {xs : List (Fin n)} {x : Fin n}
    (hx : x ∈ xs) (hn : xs.Nodup) (hclique : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → G.Adj u v) :
    G.degreeIn xs x = xs.length - 1 := by
  classical
  have h := (List.perm_cons_erase hx).countP_eq (fun y => decide (G.Adj x y))
  simp only [List.countP_cons, decide_eq_true_eq, G.loopless x, ite_false] at h
  change G.degreeIn xs x = G.degreeIn (xs.erase x) x at h
  rw [h, full_degree G, List.length_erase_of_mem hx]
  intro y hy
  exact hclique x hx y (hn.mem_erase_iff.mp hy).2 (hn.mem_erase_iff.mp hy).1.symm

private theorem minimum_two {G : Graph n} (hconn : G.IsTwoConnected) :
    ∀ x, 2 ≤ G.degreeIn (List.finRange n) x := by
  classical
  intro x
  have hn := hconn.1
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  have hab : a₀ ≠ a₁ := fun h => by
    have e : 0 = 1 := congrArg Fin.val h
    omega
  have exists_other : ∃ t : Fin n, x ≠ t := by
    by_cases h : x = a₀
    · exact ⟨a₁, h ▸ hab⟩
    · exact ⟨a₀, h⟩
  have pick (removed : Fin n) (hx : x ≠ removed) :
      ∃ z : Fin n, z ≠ removed ∧ G.Adj x z := by
    have hex : ∃ y : Fin n, y ≠ x ∧ y ≠ removed := by
      apply Classical.byContradiction
      intro h
      have subset : List.finRange n ⊆ [x, removed] := by
        intro y _
        by_cases he : y = x
        · simp [he]
        · have he' : y = removed := Classical.byContradiction (fun hr => h ⟨y, he, hr⟩)
          simp [he']
      have hsize := (List.nodup_finRange n).length_le_of_subset subset
      simp only [List.length_finRange, List.length_cons, List.length_nil] at hsize
      omega
    obtain ⟨y, hyx, hyr⟩ := hex
    obtain ⟨d, path, hpath⟩ := hconn.2 removed x y hx hyr
    cases d with
    | zero => exact False.elim (hyx (path.last.symm.trans path.first))
    | succ d =>
      let i : Fin (d + 1) := ⟨0, by omega⟩
      have hstep := path.consecutive i
      change G.Adj (path.vertex ⟨0, by omega⟩) (path.vertex i.succ) at hstep
      rw [path.first] at hstep
      exact ⟨path.vertex i.succ, hpath _, hstep⟩
  obtain ⟨t, ht⟩ := exists_other
  obtain ⟨u, _, hu⟩ := pick t ht
  obtain ⟨v, hv, he⟩ := pick u (fun h => G.loopless x (h ▸ hu))
  have hd := G.degreeIn_le_of_subset
    (show [u, v].Nodup by simp [hv.symm]) (show [u, v] ⊆ List.finRange n from fun _ _ => List.mem_finRange _) x
  simpa [Graph.degreeIn, hu, he] using hd


private theorem clique_cycle (G : Graph n) (vertices : List (Fin n)) (distinct : vertices.Nodup)
    (three : 3 ≤ vertices.length)
    (clique : ∀ x ∈ vertices,∀ y ∈ vertices,x ≠ y → G.Adj x y) :
    G.HasCycleAtLeast vertices.length := by
  let labels : Fin vertices.length → Fin n := fun i => vertices[i.val]
  have injective : Function.Injective labels := by
    intro i j same
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
  refine ⟨vertices.length,Nat.le_refl _,labels,injective,?_⟩
  intro i
  apply clique _ (List.getElem_mem _) _ (List.getElem_mem _)
  intro same
  have indices := injective same
  have different := Erdos556.next_ne (by omega : 2 ≤ vertices.length) i
  exact different (by simpa only [Erdos556.next,cycleStep] using indices)

private theorem complete_list_bound (G : Graph n) (vertices : List (Fin n)) :
    G.edgeCountIn vertices ≤ Nat.choose vertices.length 2 := by
  induction vertices with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    have degree : G.degreeIn xs x ≤ xs.length := List.countP_le_length
    have step : Nat.choose (xs.length+1) 2=xs.length+Nat.choose xs.length 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ xs.length 1
    change G.degreeIn xs x+G.edgeCountIn xs ≤ Nat.choose (xs.length+1) 2
    rw [step]
    exact Nat.add_le_add degree ih

/-- A nonempty m-core of a saturated C_{>=2m+1}-free two-connected
graph forces a genuine clique and the smaller-core deletion budget.
The core itself is recruited by the generic peeling theorem downstream. -/
theorem nonempty_core_budget {m : Nat} (G : Graph n) (two : 2 ≤ m) (large : 2*m+1 ≤ n)
    (connected : G.IsTwoConnected) (saturated : Saturated G (2*m+1))
    (avoid : ¬ G.HasCycleAtLeast (2*m+1))
    (core : G.DegreeCore m (List.finRange n)) (nonempty : core.vertices ≠ []) :
    ∃ r,m+2 ≤ r ∧ r ≤ 2*m-1 ∧
      G.edgeCount ≤ Nat.choose r 2+(2*m+1-r)*(n-r) := by
  classical
  let X := core.vertices
  let r := X.length
  have clique : ∀ u ∈ X,∀ v ∈ X,u ≠ v → G.Adj u v := by
    intro u hu v hv different
    apply Classical.byContradiction
    intro missing
    exact avoid (dense_nonadjacent_cycle (by omega) connected saturated core.nodup core.nodup
      ⟨u,v,hu,hv,different,missing⟩ (by
        intro x y h
        have left := core.min_degree x h.1
        have right := core.min_degree y h.2.1
        omega))
  obtain ⟨a,member⟩ := List.exists_mem_of_ne_nil X nonempty
  have lower : m+2 ≤ r := by
    have degree : m < G.degreeIn X a := core.min_degree a member
    have cap := G.degreeIn_le_pred_length member
    change G.degreeIn X a ≤ r-1 at cap
    omega
  have weakUpper : r ≤ 2*m := by
    apply Nat.le_of_not_lt
    intro big
    obtain ⟨length,threshold,vertices,distinct,edges⟩ := clique_cycle G X core.nodup (by omega) clique
    exact avoid ⟨length,by omega,vertices,distinct,edges⟩
  obtain ⟨smaller⟩ := G.exists_degreeCore (2*m+1-r) (List.finRange n) (List.nodup_finRange n)
  have Xsubset : X ⊆ smaller.vertices := smaller.keeps X core.nodup core.subset (by
    intro u hu
    have degree : m < G.degreeIn X u := core.min_degree u hu
    omega)
  have Ysubset : smaller.vertices ⊆ X := by
    intro u hu
    apply Classical.byContradiction
    intro outside
    have missing : ∃ a b,NonadjacentEnds G X smaller.vertices a b := by
      apply Classical.byContradiction
      intro none
      have minimum : ∀ v ∈ smaller.vertices,m < G.degreeIn smaller.vertices v := by
        intro v hv
        have monotone : G.degreeIn X v ≤ G.degreeIn smaller.vertices v :=
          G.degreeIn_le_of_subset core.nodup Xsubset v
        by_cases inside : v ∈ X
        · have degree : m < G.degreeIn X v := core.min_degree v inside
          omega
        · have all : ∀ y ∈ X,G.Adj v y := by
            intro y hy
            apply Classical.byContradiction
            intro noEdge
            exact none ⟨y,v,hy,hv,fun same => inside (same ▸ hy),fun edge => noEdge (G.symmetric edge)⟩
          have full : G.degreeIn X v=r := full_degree G X v all
          omega
      exact outside (core.keeps _ smaller.nodup smaller.subset minimum hu)
    exact avoid (dense_nonadjacent_cycle (by omega) connected saturated core.nodup smaller.nodup missing (by
      intro x y h
      have degree : G.degreeIn X x=r-1 := clique_degree G h.1 core.nodup clique
      have minimum := smaller.min_degree y h.2.1
      change 2*m+1 ≤ G.degreeIn X x+G.degreeIn smaller.vertices y
      omega))
  have upper : r ≤ 2*m-1 := by
    apply Nat.le_of_not_lt
    intro full
    have cutoff : 2*m+1-r=1 := by omega
    have all : List.finRange n ⊆ X := by
      intro u hu
      apply Ysubset
      apply smaller.keeps _ (List.nodup_finRange _) (fun _ h => h) _ hu
      intro v _
      rw [cutoff]
      exact minimum_two connected v
    have size := (List.nodup_finRange n).length_le_of_subset all
    simp only [List.length_finRange] at size
    change n ≤ r at size
    omega
  have perm := (List.perm_ext_iff_of_nodup core.nodup smaller.nodup).mpr
    (fun u => ⟨fun h => Xsubset h,fun h => Ysubset h⟩)
  have lengths := perm.length_eq.symm
  have counts := G.edgeCountIn_perm perm.symm
  have bound := smaller.budget
  rw [G.edgeCountIn_finRange,List.length_finRange,counts,lengths] at bound
  have complete : G.edgeCountIn X ≤ Nat.choose r 2 := complete_list_bound G X
  exact ⟨r,lower,upper,Nat.le_trans bound (Nat.add_le_add_right complete _)⟩

#check nonempty_core_budget
#print axioms nonempty_core_budget

end Erdos556External.KopylovCore
