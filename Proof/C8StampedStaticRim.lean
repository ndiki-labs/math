module
public meta import Lean.PrivateName
import all C8AdaptiveRimCover

/-! Christian Hissibini, private. Check suppression of shared chord classes
by their finite edge masks. -/
namespace Erdos556External.C8StampedStaticRim
open RamseyC9 ExteriorBlockReduction C8AnchorChord C8AdaptiveRimCover
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

macro "stampedRimBit%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8ThreeChordRims h.getId))

macro "stampedRimCover%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8RimCover h.getId))

def live {m : Nat} (blocked : Nat) (row : Row m) : Bool :=
  !(decide (stamp row.1 &&& blocked=stamp row.1))

structure Checked {m : Nat} (rows : List (Row m)) (limit : Nat)
    (profile : List (Fin m)) (drop : List (Record m)) : Prop where
  excluded : drop.all (recordsOK profile)=true
  total : (edgePairs m).countP C8RimCover.rim+
    rows.countP (live (stamp (drop.map Record.chord)))≤limit

structure Cell {m : Nat} (rows : List (Row m)) (limit : Nat) where
  profile : List (Fin m)
  drop : List (Record m)
  checked : Checked rows limit profile drop

theorem cap {n m base limit : Nat} (G : Graph n) (f : Fin m → Fin n)
    (long : 8≤m) (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (avoid : ¬ContainsExact G 8) (x : Fin n) (away : ∀ i,x≠f i)
    (rows : List (Row m)) (certified : C8RimCover.check rows base)
    (cell : Cell rows limit) (hits : ∀ i∈cell.profile,G.Adj x (f i)) :
    (G.induced f).edgeCount≤limit := by
  classical
  let H := G.induced f
  have hAvoid : ¬ContainsExact H 8 := fun h=>avoid (exact_cycle_of_induced G f once h)
  obtain ⟨covers,validRows,_⟩ := certified
  let present (e : Edge m) : Bool := decide (H.Adj e.1 e.2)
  let active : Row m → Bool := live (stamp (cell.drop.map Record.chord))
  have rejected (e : Edge m) (member : e∈cell.drop.map Record.chord) :
      ¬G.Adj (f e.1) (f e.2) := by
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp member
    have ok := List.all_eq_true.mp cell.checked.excluded r inside
    simp only [recordsOK,Bool.and_eq_true,List.contains_iff_mem] at ok
    exact forbidden G f once rim avoid x away (hits _ ok.1.1) (hits _ ok.1.2) (of_decide_eq_true ok.2)
  have count (classes : List (Row m))
      (valid : ∀ row∈classes,row.1.Pairwise (fun a b=>C8RimCover.excludes row.2 a b=true)) :
      (classes.flatMap Prod.fst).countP present≤classes.countP active := by
    induction classes with
    | nil => simp
    | cons row rest ih =>
      have first : row.1.countP present≤(if active row then 1 else 0) := by
        by_cases yes : active row=true
        · simpa [yes,present] using (stampedRimCover% Erdos556External.C8RimCover.rowCount)
            H rim hAvoid row.2 row.1 (valid row (by simp))
        have stampEq : stamp row.1 &&& stamp (cell.drop.map Record.chord)=stamp row.1 := by
          simpa [active,live] using yes
        have included : row.1⊆cell.drop.map Record.chord :=
          (stampedRimBit% Erdos556External.C8ThreeChordRims.subset_of_stamps) stampEq
        have zero : row.1.countP present=0 := by
          apply List.countP_eq_zero.mpr
          intro e here
          simp [present,H,Graph.induced,rejected e (included here)]
        simp [zero]
      have tail := ih (fun r mem=>valid r (List.mem_cons_of_mem _ mem))
      simp only [List.flatMap_cons,List.countP_append,List.countP_cons]
      omega
  have paid := count rows validRows
  have transfer := ((stampedRimCover% Erdos556External.C8RimCover.sort_perm)
    (rows.flatMap Prod.fst)).countP_eq present
  rw [covers] at transfer
  have eq := (stampedRimCover% Erdos556External.C8RimCover.countPartition) H long rim hAvoid
  change H.edgeCount=(edgePairs m).countP C8RimCover.rim+(C8RimCover.chords m).countP present at eq
  have savings := cell.checked.total
  change (edgePairs m).countP C8RimCover.rim+rows.countP active≤limit at savings
  change H.edgeCount≤limit
  omega

#print axioms cap
end Erdos556External.C8StampedStaticRim
