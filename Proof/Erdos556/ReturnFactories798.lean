module
import all Erdos556.JWitnessRecruitment798

/-! Private #556, Christian Hissibini.
Connect recruited real returns to the parent cycle/window consumer. For the
rho370 profile798..1322, the low-family caps, real clean cut and size of J
produce a reserve and returns before any free path. A supplied free path
then yields failed windows/red fans under cycle-freeness. FLPS and recruitment
of the clean cut/low-family caps remain explicitly OPEN.
-/
namespace Erdos556.ReturnFactories798

open OddWindows OddReturn CommonNeighbourPools ReserveWindow798 JWitnessRecruitment798

def Ready {N : Nat} (m : Nat) (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin (witnessOrder m) → Fin N) (free : List (Fin N)) : Prop :=
  ∀ inside : Path (fun x y => colour x y=c) (gap m+1),
    (∀ j, inside.vertex j ∈ free) → ∀ u v : Fin (witnessOrder m), u ≠ v →
      colour (inside.vertex ⟨gap m, by omega⟩) (W u)=c →
      colour (W v) (inside.vertex ⟨0, by omega⟩)=c → Nonempty (ReturnFor colour c inside W)

theorem prepare_from_J {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices witnesses : List (Fin N)) (distinct : vertices.Nodup) (witnessDistinct : witnesses.Nodup)
    (colour : EdgeColouring N) (symmetric : ∀ x y, colour x y=colour y x)
    (c d : Fin 3) (different : c ≠ d)
    (bicolour : ∀ u ∈ witnesses, ∀ x ∈ vertices, colour u x=c ∨ colour u x=d)
    (outside : ∀ x ∈ vertices, ∀ u ∈ witnesses, x ≠ u)
    (left right : Fin N → Bool) (cover : ∀ x ∈ vertices, (left x || right x)=true)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (leftOrder : minimumOrder m+134 ≤ (vertices.filter left).length)
    (rightOrder : minimumOrder m+134 ≤ (vertices.filter right).length)
    (capC : LowFamilyCap vertices witnesses colour c m)
    (capD : LowFamilyCap vertices witnesses colour d m)
    (many : 2*witnessOrder m-1 ≤ witnesses.length) :
    ∃ (chosen : Fin 3) (W : Fin (witnessOrder m) → Fin N) (banned reserve : List (Fin N)),
      (chosen=c ∨ chosen=d) ∧ Function.Injective W ∧ (∀ j, W j ∈ witnesses) ∧
      banned.Nodup ∧ banned.length ≤ 134 ∧ reserve.Nodup ∧
      reserve ⊆ freePool vertices banned left ∧
      (DistinctRepresentatives.available (freePool vertices banned left) reserve).length=freeOrder m ∧
      Ready m colour chosen W (DistinctRepresentatives.available (freePool vertices banned left) reserve) := by
  obtain ⟨chosen, pivots, remaining, chosenColour, pivotSize, size, witnessND, subset, majority, high⟩ :=
    recruit_witnesses m lower vertices witnesses witnessDistinct colour c d different bicolour capC capD many
  obtain ⟨W, banned, reserve, WDistinct, WFamily, bannedDistinct, removed, reserveDistinct,
    reserveSubset, freeSize, returns⟩ := PreparedReturns798.prepare_from_selected_pivots m lower upper
      vertices pivots remaining distinct colour chosen symmetric left right cover separate leftOrder rightOrder
      size witnessND pivotSize (fun x hx u hu => outside x hx u (subset hu)) majority high
  refine ⟨chosen, W, banned, reserve, chosenColour, WDistinct, ?_, bannedDistinct, removed,
    reserveDistinct, reserveSubset, freeSize, returns⟩
  intro j
  exact subset (WFamily.mem_iff.mp (List.mem_ofFn.mpr ⟨j, rfl⟩))

theorem window_return {N q : Nat} (m : Nat) (colour : EdgeColouring N) (c : Fin 3)
    (symmetric : ∀ x y, colour x y=colour y x)
    (W : Fin (witnessOrder m) → Fin N) (free : List (Fin N)) (ready : Ready m colour c W free)
    (p : Path (fun x y => colour x y=c) q) (pathFree : ∀ j, p.vertex j ∈ free)
    (i : Fin (q-gap m))
    (firstTwo : TwoAttachments (fun x y => colour x y=c) W (p.vertex (left i)))
    (lastTwo : TwoAttachments (fun x y => colour x y=c) W (p.vertex (right i))) :
    Nonempty (ReturnFor colour c (p.window (D := gap m) i) W) := by
  have ends := p.window_ends (D := gap m) i
  have freeWindow : ∀ j, (p.window (D := gap m) i).vertex j ∈ free := by
    intro j
    exact pathFree ⟨i.val+j.val, by omega⟩
  obtain ⟨u, _, _, exit, _⟩ := lastTwo
  obtain ⟨v, v', differentVV', firstV, firstV'⟩ := firstTwo
  have build (v : Fin (witnessOrder m)) (differentUV : u ≠ v)
      (enter : colour (p.vertex (left i)) (W v)=c) :
      Nonempty (ReturnFor colour c (p.window (D := gap m) i) W) := by
    apply ready (p.window (D := gap m) i) freeWindow u v differentUV
    · simpa only [ends.2] using exit
    · rw [ends.1]
      exact (symmetric _ _).trans enter
  by_cases differentUV : u ≠ v
  · exact build v differentUV firstV
  · have equal : u=v := Classical.not_not.mp differentUV
    exact build v' (fun same => differentVV' (equal.symm.trans same)) firstV'

theorem failed_windows {N q : Nat} (m : Nat) (lower : 798 ≤ m)
    (colour : EdgeColouring N) (c : Fin 3) (symmetric : ∀ x y, colour x y=colour y x)
    (W : Fin (witnessOrder m) → Fin N) (free : List (Fin N)) (ready : Ready m colour c W free)
    (p : Path (fun x y => colour x y=c) q) (pathFree : ∀ j, p.vertex j ∈ free)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∀ i : Fin (q-gap m),
      ¬ (TwoAttachments (fun x y => colour x y=c) W (p.vertex (left i)) ∧
        TwoAttachments (fun x y => colour x y=c) W (p.vertex (right i))) := by
  exact failedWindowsOfReturns c p W (RecruitedReturn798.exact_cycle_length m lower) cycleFree
    (window_return m colour c symmetric W free ready p pathFree)

theorem red_fans {N q : Nat} (m : Nat) (lower : 798 ≤ m)
    (colour : EdgeColouring N) (red green : Fin 3) (symmetric : ∀ x y, colour x y=colour y x)
    (W : Fin (witnessOrder m) → Fin N) (free : List (Fin N)) (ready : Ready m colour green W free)
    (p : Path (fun x y => colour x y=green) q) (pathFree : ∀ j, p.vertex j ∈ free)
    (window : gap m < q) (short : q ≤ 2*gap m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (cut : ∀ j k, colour (p.vertex j) (W k)=red ∨ colour (p.vertex j) (W k)=green)
    (reserved : Fin N → Prop) (fresh : ∀ j, ¬ reserved (p.vertex j)) :
    ∃ anchors : Fin (q-gap m) → Fin N,
      Function.Injective anchors ∧
      (∀ i, ¬ TwoAttachments (fun x y => colour x y=green) W (anchors i)) ∧
      (∀ i, ∃ exceptional : Fin (witnessOrder m), ∀ k, k ≠ exceptional → colour (anchors i) (W k)=red) ∧
      (∀ i, ¬ reserved (anchors i)) ∧
      (∀ i, anchors i=(p.window (D := gap m) i).vertex ⟨0, by omega⟩ ∨
        anchors i=(p.window (D := gap m) i).vertex ⟨gap m, by omega⟩) := by
  have witnesses : 0 < witnessOrder m := by unfold witnessOrder; omega
  exact redAnchorsOfCycleFree red green p W window short witnesses
    (RecruitedReturn798.exact_cycle_length m lower) cycleFree
    (window_return m colour green symmetric W free ready p pathFree) cut reserved fresh

end Erdos556.ReturnFactories798
