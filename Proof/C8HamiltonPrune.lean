module
public meta import Lean.PrivateName
import all C8ThreeChordRims

/-! Christian Hissibini, private. Normalize an allowed chord and remove
its length when the conditional certificate pays below the density. -/
namespace Erdos556External.C8HamiltonPrune
open RamseyC9 ExteriorBlockReduction C8RimCover C8ThreeChordRims
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

macro "hamiltonCountFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8ThreeChordRims h.getId))

macro "hamiltonSpanFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8OrderTwentyOne h.getId))

def initial (m : Nat) : List Nat :=
  (List.range (m/2+1)).filter (fun k=>decide (2≤k ∧ k≠7))

theorem initial_allowed {m : Nat} (G : Graph m) (long : 8≤m)
    (rim : ∀ i,G.Adj i (cycleStep i 1)) (avoid : ¬ContainsExact G 8) : Allowed G (initial m) := by
  intro i d short adjacent
  by_cases one : d=1
  · exact Or.inl one
  right
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),decide_eq_true ?_⟩
  have pos : d≠0 := by
    intro zero
    subst d
    have fixed : cycleStep i 0=i := Fin.ext (by simp [cycleStep,Nat.mod_eq_of_lt i.isLt])
    rw [fixed] at adjacent
    exact G.loopless i adjacent
  have noSeven : d≠7 := by
    intro seven
    subst d
    exact C8RimCover.noSevenJump G long rim avoid i adjacent
  exact ⟨by omega,noSeven⟩

def Certificate (m limit : Nat) (allowed : List Nat) (d : Nat) : Prop :=
  ∃ fixed : Edge m, ∃ plan : Plan m,
    fixed.1.val=0 ∧ fixed.2.val=d ∧ C8ThreeChordRims.check allowed fixed plan limit

def Stage (m limit : Nat) (before after : List Nat) : Prop :=
  ∀ d∈before,d∉after → Certificate m limit before d

private theorem rotation {m : Nat} (base v : Fin m) (d : Nat) :
    cycleStep base (cycleStep v d).val=cycleStep (cycleStep base v.val) d := by
  apply Fin.ext
  change (base.val+(v.val+d)%m)%m=((base.val+v.val)%m+d)%m
  rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

theorem prune {m limit : Nat} (G : Graph m) (long : 8≤m) (rim : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) (large : limit<G.edgeCount) {before after : List Nat}
    (known : Allowed G before) (rules : Stage m limit before after) : Allowed G after := by
  intro i d small adj
  rcases known i d small adj with one|was
  · exact Or.inl one
  right
  by_contra missing
  obtain ⟨fixed,plan,zero,gap,cert⟩ := rules d was missing
  let turn (j : Fin m) := cycleStep i j.val
  let H := G.induced turn
  have inj : Function.Injective turn := cycleRotation_injective i
  have hRim (j : Fin m) : H.Adj j (cycleStep j 1) := by
    change G.Adj (turn j) (cycleStep i (cycleStep j 1).val)
    rw [rotation]
    exact rim _
  have hKnown : Allowed H before := by
    intro j k little hit
    change G.Adj (turn j) (cycleStep i (cycleStep j k).val) at hit
    rw [rotation] at hit
    exact known (turn j) k little hit
  have hAvoid : ¬ContainsExact H 8 := fun h=>avoid (exact_cycle_of_induced G turn inj h)
  have fixedFirst : turn fixed.1=i := by
    change cycleStep i fixed.1.val=i
    rw [zero]
    exact Fin.ext (by simp [cycleStep,Nat.mod_eq_of_lt i.isLt])
  have fixedSecond : turn fixed.2=cycleStep i d := by
    change cycleStep i fixed.2.val=cycleStep i d
    rw [gap]
  have real : H.Adj fixed.1 fixed.2 := by
    change G.Adj (turn fixed.1) (turn fixed.2)
    rwa [fixedFirst,fixedSecond]
  have contradictionBound := C8ThreeChordRims.edge_cap H long hRim hAvoid before hKnown fixed real plan cert
  have same : H.edgeCount=G.edgeCount :=
    (hamiltonSpanFact% Erdos556External.C8OrderTwentyOne.spanning_count) G turn inj
  rw [same] at contradictionBound
  omega

theorem count_only {m limit : Nat} (G : Graph m) (long : 8≤m)
    (rim : ∀ i,G.Adj i (cycleStep i 1)) (avoid : ¬ContainsExact G 8)
    (lengths : List Nat) (known : Allowed G lengths)
    (numeric : (edgePairs m).countP C8RimCover.rim+(legalChords m lengths).length≤limit) :
    G.edgeCount≤limit := by
  classical
  rw [(hamiltonCountFact% Erdos556External.C8ThreeChordRims.count_chords) G long rim avoid lengths known]
  exact (Nat.add_le_add_left List.countP_le_length _).trans numeric

#print axioms prune
#print axioms count_only
end Erdos556External.C8HamiltonPrune
