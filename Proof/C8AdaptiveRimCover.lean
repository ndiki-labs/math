module
public meta import Lean.PrivateName
import all C8ThreeChordRims
import all C8AdaptiveRow
import all C8FastRimProfiles

/-! Christian Hissibini, private. Cover the still permitted chords separately
for each verified exterior attachment profile. -/
namespace Erdos556External.C8AdaptiveRimCover
open RamseyC9 ExteriorBlockReduction C8AnchorChord
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "adaptBit%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8ThreeChordRims h.getId))

macro "adaptCover%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8RimCover h.getId))

macro "adaptBlock%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BlockDecomposition h.getId))

structure Plan (m : Nat) where
  drop : List (Record m)
  rows : List (C8AdaptiveRow.Row m)

def stamp {m : Nat} (edges : List (Edge m)) : Nat :=
  (adaptBit% Erdos556External.C8ThreeChordRims.stamp) edges

def recordsOK {m : Nat} (A : List (Fin m)) (r : Record m) : Bool :=
  A.contains r.a && A.contains r.b && test r.a r.b r.chord r.split r.left r.right

abbrev written {m : Nat} (plan : Plan m) : List (Edge m) :=
  plan.drop.map Record.chord++plan.rows.flatMap Prod.fst

structure Checked {m : Nat} (profile : List (Fin m)) (plan : Plan m) (limit : Nat) : Prop where
  covers : (stamp (C8RimCover.chords m) &&& stamp (written plan))=stamp (C8RimCover.chords m)
  excluded : plan.drop.all (recordsOK profile)=true
  clashes : plan.rows.all (fun row=>decide
    (row.1.Pairwise (fun a b=>C8AdaptiveRow.without profile row.2 a b=true)))=true
  total : (edgePairs m).countP C8RimCover.rim+plan.rows.length≤limit

structure Cell (m limit : Nat) where
  profile : List (Fin m)
  plan : Plan m
  checked : Checked profile plan limit

theorem cap {n m limit : Nat} (G : Graph n) (f : Fin m → Fin n)
    (lo : 8≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (avoid : ¬ContainsExact G 8) (x : Fin n) (away : ∀ i,x≠f i)
    (cell : Cell m limit) (hits : ∀ i∈cell.profile,G.Adj x (f i)) :
    (G.induced f).edgeCount≤limit := by
  classical
  let H := G.induced f
  have no : ¬ContainsExact H 8 := fun yes=>avoid (exact_cycle_of_induced G f once yes)
  let paid (e : Edge m) := decide (H.Adj e.1 e.2)
  have covered : C8RimCover.chords m⊆written cell.plan :=
    (adaptBit% Erdos556External.C8ThreeChordRims.subset_of_stamps) cell.checked.covers
  have zeros : (cell.plan.drop.map Record.chord).countP paid=0 := by
    apply List.countP_eq_zero.mpr
    intro e mem
    obtain ⟨r,listed,rfl⟩ := List.mem_map.mp mem
    have ok := List.all_eq_true.mp cell.checked.excluded r listed
    simp only [recordsOK,Bool.and_eq_true,List.contains_iff_mem] at ok
    have noEdge := forbidden G f once rim avoid x away (hits _ ok.1.1) (hits _ ok.1.2)
      (of_decide_eq_true ok.2)
    simpa [paid,H,Graph.induced] using noEdge
  have each (row : C8AdaptiveRow.Row m) (mem : row∈cell.plan.rows) : row.1.countP paid≤1 := by
    have witnesses := of_decide_eq_true (List.all_eq_true.mp cell.checked.clashes row mem)
    exact C8AdaptiveRow.count G f once rim avoid x away cell.profile hits row.1 row.2 witnesses
  have sum (rows : List (C8AdaptiveRow.Row m)) (sub : rows⊆cell.plan.rows) :
      (rows.flatMap Prod.fst).countP paid≤rows.length := by
    induction rows with
    | nil => simp
    | cons row rest ih =>
      have capped := each row (sub (by simp))
      have tail := ih (fun _ mem=>sub (List.mem_cons_of_mem _ mem))
      simp only [List.flatMap_cons,List.countP_append,List.length_cons]
      omega
  have caps := sum cell.plan.rows (List.Subset.refl _)
  have distinct : (C8RimCover.chords m).Nodup :=
    ((adaptBlock% RamseyC9.edgePairs_nodup) m).filter _
  have transfer := (List.Nodup.length_le_of_subset (distinct.filter paid))
    (show (C8RimCover.chords m).filter paid⊆(written cell.plan).filter paid from fun _ mem=>
      List.mem_filter.mpr ⟨covered (List.mem_filter.mp mem).1,(List.mem_filter.mp mem).2⟩)
  rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter] at transfer
  simp only [written,List.countP_append,zeros,Nat.zero_add] at transfer
  have eq := (adaptCover% Erdos556External.C8RimCover.countPartition) H lo rim no
  change H.edgeCount=(edgePairs m).countP C8RimCover.rim+(C8RimCover.chords m).countP paid at eq
  have total := cell.checked.total
  change H.edgeCount≤limit
  omega

theorem actual {n m k limit : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 9≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    (x : Fin n) (away : ∀ i,x≠f i) (positive : 1≤k) (attaches : k≤G.neighbourCountOn f x)
    (cells : List (Cell m limit)) (covers : C8FastRimProfiles.normalized m k⊆cells.map Cell.profile) :
    (G.induced f).edgeCount≤limit := by
  obtain ⟨g,inj,edges,off,eq,profile,mem,hits⟩ :=
    C8AnchorProfile.choose_profile G f lo once rim longest avoid x away positive attaches
  obtain ⟨cell,_,rfl⟩ := List.mem_map.mp (covers (C8FastRimProfiles.covers m k mem))
  rw [←eq]
  exact cap G g (by omega) inj edges avoid x off cell hits

#print axioms actual
end Erdos556External.C8AdaptiveRimCover
