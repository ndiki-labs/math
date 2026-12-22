module
import all Erdos556.IncidenceCodegrees
import all Erdos556.CommonNeighbourPools
import all Erdos556.ReserveWindow798

/-! Private #556, Christian Hissibini.
Source r85: the full-cut degree double count yields independence<=64 and
therefore a cover by<=64 disjoint strong paths. The actual cut order and the
majority degrees are inputs, not transported from an arbitrary restriction.
The525 local margin checks are reflected; they do not close the main window.
-/
namespace Erdos556.StrongPathCover

open IncidenceCodegrees MinimalPathCover ReserveWindow798

def Strong (anchors : List A) (adj : V → A → Bool) (bound : Nat) (u v : V) : Prop :=
  u ≠ v ∧ bound+1 ≤ codegree anchors adj u v

theorem codegree_symm (anchors : List A) (adj : V → A → Bool) (u v : V) :
    codegree anchors adj u v=codegree anchors adj v u := by
  unfold codegree
  congr 1
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

theorem independence_64 (anchors : List A) (adj : V → A → Bool) (witnesses : List V)
    (bound : Nat) (majority : ∀ u ∈ witnesses, anchors.length ≤ 2*degree anchors adj u)
    (margin : 2080*bound < 512*anchors.length)
    (xs : List V) (subset : xs ⊆ witnesses) (distinct : xs.Nodup)
    (independent : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → ¬ Strong anchors adj bound u v) :
    xs.length ≤ 64 := by
  apply Nat.le_of_not_lt
  intro many
  let ys := xs.take 65
  have ysSize : ys.length=65 := by simp [ys]; omega
  have ysDistinct : ys.Nodup := (List.take_sublist 65 xs).nodup distinct
  obtain ⟨u, hu, v, hv, different, large⟩ := strong_pair_65 anchors adj ys ysDistinct ysSize bound
    (fun u hu => majority u (subset (List.mem_of_mem_take hu))) margin
  exact independent u (List.mem_of_mem_take hu) v (List.mem_of_mem_take hv) different ⟨different, large⟩

theorem strong_path_cover (anchors : List A) (adj : V → A → Bool) (witnesses : List V)
    (distinct : witnesses.Nodup) (bound : Nat)
    (majority : ∀ u ∈ witnesses, anchors.length ≤ 2*degree anchors adj u)
    (margin : 2080*bound < 512*anchors.length) :
    ∃ paths, Cover (Strong anchors adj bound) witnesses paths ∧ paths.length ≤ 64 := by
  have symmetric : ∀ {u v}, Strong anchors adj bound u v → Strong anchors adj bound v u := by
    intro u v h
    exact ⟨h.1.symm, by simpa [codegree_symm anchors adj v u] using h.2⟩
  exact cover_of_independence_bound symmetric witnesses distinct 64
    (independence_64 anchors adj witnesses bound majority margin)

def marginB (m : Nat) : Bool := decide
  (2080*(2*m-witnessOrder m) < 512*(2*(minimumOrder m+134)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem margins_check : (List.range 525).all (fun i => marginB (798+i))=true := by decide

theorem margin_798 (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322) (N : Nat)
    (cutOrder : 2*(minimumOrder m+134) ≤ N) : 2080*(2*m-witnessOrder m) < 512*N := by
  have member : m-798 ∈ List.range 525 := List.mem_range.mpr (by omega)
  have checked := (List.all_eq_true.mp margins_check) (m-798) member
  have margin : 2080*(2*m-witnessOrder m) < 512*(2*(minimumOrder m+134)) := by
    have h := of_decide_eq_true checked
    simpa [show 798+(m-798)=m by omega, marginB] using h
  omega

theorem strong_path_cover_798 {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices witnesses : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : witnesses.Nodup)
    (majority : ∀ u ∈ witnesses,
      vertices.length ≤ 2*(CommonNeighbourPools.neighbours vertices colour c u).length)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    ∃ paths,
      Cover (fun u v => u ≠ v ∧ 2*m-witnessOrder m+1 ≤
        (CommonNeighbourPools.common vertices colour c u v).length) witnesses paths ∧
      paths.length ≤ 64 := by
  exact strong_path_cover vertices (fun u x => decide (colour u x=c)) witnesses distinct
    (2*m-witnessOrder m) majority (margin_798 m lower upper vertices.length cutOrder)

end Erdos556.StrongPathCover
