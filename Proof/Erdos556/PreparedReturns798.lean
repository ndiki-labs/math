module
import all Erdos556.SevenPivotRecruitment
import all Erdos556.RecruitedReturn798

/-! Private #556, Christian Hissibini.
Recruit the strong cover, cyclic order, seven block, actual weak transitions,
R0 and common reserve from70 selected high witnesses on the full real cut.
The future internal path is quantified AFTER these choices. Selecting those
witnesses from J, the low-family cap and FLPS remain upstream obligations.
-/
namespace Erdos556.PreparedReturns798

open CommonNeighbourPools ReserveWindow798 OddWindows OddReturn MinimalPathCover

theorem cut_size_exact (vertices : List V) (left right : V → Bool)
    (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false) :
    (vertices.filter left).length+(vertices.filter right).length=vertices.length := by
  induction vertices with
  | nil => simp
  | cons x xs ih =>
    have covered := cover x (by simp)
    have apart := separate x (by simp)
    have tail := ih (fun y hy => cover y (List.mem_cons_of_mem x hy))
      (fun y hy => separate y (List.mem_cons_of_mem x hy))
    cases hl : left x <;> cases hr : right x <;> simp [hl, hr] at * <;> omega

theorem strong_threshold (m : Nat) (lower : 798 ≤ m) :
    gap m+1+(witnessOrder m-1)=2*m-witnessOrder m+1 := by
  unfold gap witnessOrder
  omega

theorem prepare_from_selected_pivots {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices pivots remaining : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (c : Fin 3) (symmetric : ∀ x y, colour x y=colour y x)
    (left right : Fin N → Bool) (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (leftOrder : minimumOrder m+134 ≤ (vertices.filter left).length)
    (rightOrder : minimumOrder m+134 ≤ (vertices.filter right).length)
    (witnessSize : (pivots++remaining).length=witnessOrder m)
    (witnessDistinct : (pivots++remaining).Nodup) (pivotSize : pivots.length=70)
    (outside : ∀ x ∈ vertices, ∀ y ∈ pivots++remaining, x ≠ y)
    (majority : ∀ y ∈ pivots++remaining, vertices.length ≤ 2*(neighbours vertices colour c y).length)
    (highDegree : ∀ y ∈ pivots, 2000*(neighbours vertices colour c y).length >
      1000*vertices.length+740*m) :
    ∃ (W : Fin (witnessOrder m) → Fin N) (banned reserve : List (Fin N)),
      Function.Injective W ∧ (List.ofFn W).Perm (pivots++remaining) ∧
      banned.Nodup ∧ banned.length ≤ 134 ∧ reserve.Nodup ∧
      reserve ⊆ freePool vertices banned left ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=freeOrder m ∧
      ∀ (inside : Path (fun x y => colour x y=c) (gap m+1)),
        (∀ j, inside.vertex j ∈ DistinctRepresentatives.available (freePool vertices banned left) reserve) →
        ∀ u v : Fin (witnessOrder m), u ≠ v →
          colour (inside.vertex ⟨gap m, by omega⟩) (W u)=c →
          colour (W v) (inside.vertex ⟨0, by omega⟩)=c →
          Nonempty (ReturnFor colour c inside W) := by
  classical
  have cutOrder : 2*(minimumOrder m+134) ≤ vertices.length := by
    have total := cut_size_exact vertices left right cover separate
    omega
  let good := fun u v => u ≠ v ∧ 2*m-witnessOrder m+1 ≤ (common vertices colour c u v).length
  have remainingDistinct := (List.nodup_append.mp witnessDistinct).2.1
  obtain ⟨paths, pathCover, few⟩ := StrongPathCover.strong_path_cover_798 m lower upper vertices remaining
    colour c remainingDistinct (fun y hy => majority y (List.mem_append_right pivots hy)) cutOrder
  obtain ⟨W, t, weak, WDistinct, WFamily, budget, weakDistinct, incident, coverage, block⟩ :=
    SevenPivotRecruitment.recruit_order (good := good) (fun x => x ∈ pivots) pivots remaining
      (witnessOrder m) witnessSize witnessDistinct pivotSize (fun _ hx => hx) paths pathCover few
  have memberW (j : Fin (witnessOrder m)) : W j ∈ pivots++remaining :=
    WFamily.mem_iff.mp (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have room : 0+7 ≤ witnessOrder m := by
    simp only [List.length_append] at witnessSize
    omega
  have weakCoverage : ∀ j,
      (common vertices colour c (W j) (W (next j))).length < gap m+1+(witnessOrder m-1) →
      ∃ i, weak i=j := by
    intro j small
    apply coverage j
    intro strong
    have same := strong_threshold m lower
    exact Nat.not_lt_of_ge strong.2 (by simpa [same] using small)
  obtain ⟨banned, reserve, bannedDistinct, removed, reserveDistinct, reserveSubset, freeSize, returns⟩ :=
    RecruitedReturn798.prepare_all_returns m lower upper vertices distinct colour c symmetric left right
      cover separate leftOrder W WDistinct (fun x hx j => outside x hx (W j) (memberW j))
      (fun j => majority (W j) (memberW j)) (fun j => W j ∈ pivots)
      (fun j hj => highDegree (W j) hj) weak weakDistinct budget incident weakCoverage 0 room
      (fun j _ hj => block j hj)
  exact ⟨W, banned, reserve, WDistinct, WFamily, bannedDistinct, removed, reserveDistinct,
    reserveSubset, freeSize, returns⟩

end Erdos556.PreparedReturns798
