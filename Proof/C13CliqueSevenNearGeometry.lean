module
import all C13CliqueSevenMixedCaps

/-! Christian Hissibini, private. Consecutive triples carry one
anchor, and actual edges incident to their groups force shorter returns. -/
namespace Erdos556External.C13CliqueSevenNearGeometry

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueSevenOffRows C13CliqueSevenLongRows
open C13CliqueSevenBandPaths C13CliqueSevenPairCertificates C13CliqueSevenTripleTypes
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

def Near (left : Bool) (M : Shortest G f 5) (z : Fin n) : Prop :=
  if left then NearLeft M z else NearRight M z

def endLabel (left : Bool) (M : Shortest G f 5) : Fin 7 :=
  if left then M.route.a else M.route.b

theorem right_anchor (M : Shortest G f 5) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (near : NearLeft M z) {b : Fin 7} (edge : G.adj z (f b)=true) : b=M.route.b := by
  by_contra ne
  have hit : 2∈slots M z := by rcases near with h|h <;> apply h <;> simp
  obtain ⟨i,val,link⟩ := (witnessed M z 2).mp hit
  exact C13CliqueSevenLongGeometry.no_late_attachment M i (by omega) (by omega)
    z out off link b M.route.b edge M.route.last ne

theorem left_anchor (M : Shortest G f 5) (long : 11≤M.length) {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (near : NearRight M z) {b : Fin 7} (edge : G.adj z (f b)=true) : b=M.route.a := by
  by_contra ne
  have hit : M.length-2∈slots M z := by rcases near with h|h <;> apply h <;> simp
  obtain ⟨i,val,link⟩ := (witnessed M z _).mp hit
  exact C13CliqueSevenLongGeometry.no_early_attachment M i (by omega) (by omega) z out off
    ((G.symm _ _).trans link) M.route.a b M.route.first edge (Ne.symm ne)

theorem no_multiple (M : Shortest G f 5) (long : 11≤M.length) {left : Bool} {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (near : Near left M z) : (attachments G f z).card≤1 := by
  classical
  let target := if left then M.route.b else M.route.a
  have subset : attachments G f z⊆{target} := by
    intro x hx
    have edge := attached hx
    apply Finset.mem_singleton.mpr
    cases left
    · exact left_anchor M long out off near edge
    exact right_anchor M long out off near edge
  exact (Finset.card_le_card subset).trans (by simp)

theorem opposite (M : Shortest G f 5) (long : 11≤M.length) {left : Bool} {z : Fin n}
    (out : z∉Set.range f) (off : z∉Set.range M.route.path.vertex)
    (near : Near left M z) (live : 0<(attachments G f z).card) :
    ∃ b,b≠endLabel left M ∧ G.adj z (f b)=true := by
  classical
  obtain ⟨b,found⟩ := Finset.card_pos.mp live
  have edge := attached found
  refine ⟨b,?_,edge⟩
  cases left
  · have eq := left_anchor M long out off near edge
    exact eq.symm ▸ M.route.distinct
  have eq := right_anchor M long out off near edge
  exact eq.symm ▸ M.route.distinct.symm

private def inner (left : Bool) : Fin 10 := if left then 2 else 7
private def outer (left : Bool) : Fin 10 := if left then 1 else 8
private def finish (left : Bool) : Fin 10 := if left then 0 else 9

theorem first_edge (M : Shortest G f 5) (long : 11≤M.length) (left : Bool)
    {u x y : Fin n} (ux : u≠x) (uy : u≠y) (xy : x≠y)
    (uOut : u∉Set.range f) (xOut : x∉Set.range f) (yOut : y∉Set.range f)
    (uOff : u∉Set.range M.route.path.vertex) (xOff : x∉Set.range M.route.path.vertex)
    (yOff : y∉Set.range M.route.path.vertex) (xNear : Near left M x) (yNear : Near left M y)
    {a : Fin 7} (diff : a≠endLabel left M) (atStart : G.adj u (f a)=true) :
    G.adj u x≠true := by
  intro uxEdge
  let X : Fin 3 ↪ Fin n := ⟨![u,x,y],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [ux,uy,xy,ux.symm,uy.symm,xy.symm] at eq ⊢ <;> omega⟩
  let contact (i : Fin 3) (j : Fin 10) := decide (i≠0 ∧ (j=inner left ∨ j=outer left))
  let extra (i j : Fin 3) := decide (i=0 ∧ j=1)
  let w : Fin 6→Fin 10⊕Fin 3 :=
    ![.inr 0,.inr 1,.inl (inner left),.inr 2,.inl (outer left),.inl (finish left)]
  have out (i : Fin 3) : X i∉Set.range f := by fin_cases i <;> assumption
  have off (i : Fin 3) : X i∉Set.range M.route.path.vertex := by fin_cases i <;> assumption
  have supports (z : Fin n) (hz : Near left M z) (i : Fin 10) (place : i=inner left ∨ i=outer left) :
      bandIndex M.length i∈slots M z := by
    cases left
    · exact near_right_matches hz i (by simpa [inner,outer,bandSlots,or_comm] using place)
    exact near_left_matches hz i (by simpa [inner,outer,bandSlots,or_comm] using place)
  have contacts (i : Fin 3) (j : Fin 10) (hit : contact i j=true) :
      bandIndex M.length j∈slots M (X i) := by
    obtain ⟨different,place⟩ := of_decide_eq_true hit
    fin_cases i
    · exact (different rfl).elim
    · exact supports x xNear j place
    exact supports y yNear j place
  have actual (i j : Fin 3) (hit : extra i j=true) : G.adj (X i) (X j)=true := by
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
    exact uxEdge
  have once : Function.Injective w := by
    cases left <;> decide +kernel
  have steps : ∀ i : Fin 5,edge contact extra (w i.castSucc) (w i.succ)=true := by
    cases left <;> decide +kernel
  refine excludes M long X out off contact extra contacts actual (by decide : 5≤5) (by omega) w once steps
    a (endLabel left M) diff atStart ?_
  change G.adj (vertex M long X (.inl (finish left))) (f (endLabel left M))=true
  cases left
  · rw [show finish false=9 from rfl,last_band]
    exact M.route.last
  rw [show finish true=0 from rfl,first_band]
  exact M.route.first

theorem opposite_no_edge (M : Shortest G f 5) (long : 11≤M.length) {x y : Fin n}
    (xOut : x∉Set.range f) (yOut : y∉Set.range f)
    (xOff : x∉Set.range M.route.path.vertex) (yOff : y∉Set.range M.route.path.vertex)
    (xNear : NearLeft M x) (yNear : NearRight M y) : G.adj x y≠true := by
  intro xy
  have ne : x≠y := by rintro rfl;simp [G.loopless] at xy
  let X : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp at eq ⊢ <;> omega⟩
  let contact (i : Fin 2) (j : Fin 10) := decide (j=(if i=0 then 2 else 8))
  let extra (i j : Fin 2) := decide (i=0 ∧ j=1)
  let w : Fin 7→Fin 10⊕Fin 2 := ![.inl 0,.inl 1,.inl 2,.inr 0,.inr 1,.inl 8,.inl 9]
  have out (i : Fin 2) : X i∉Set.range f := by fin_cases i <;> assumption
  have off (i : Fin 2) : X i∉Set.range M.route.path.vertex := by fin_cases i <;> assumption
  have contacts (i : Fin 2) (j : Fin 10) (hit : contact i j=true) :
      bandIndex M.length j∈slots M (X i) := by
    have eq := of_decide_eq_true hit
    fin_cases i
    · have jEq : j=2 := eq
      subst j
      exact near_left_matches xNear 2 (by decide +kernel)
    have jEq : j=8 := eq
    subst j
    exact near_right_matches yNear 8 (by decide +kernel)
  have actual (i j : Fin 2) (hit : extra i j=true) : G.adj (X i) (X j)=true := by
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true hit
    exact xy
  refine excludes M long X out off contact extra contacts actual (by decide : 5≤6) (by omega) w
    (by decide +kernel) (by decide +kernel) M.route.a M.route.b M.route.distinct ?_ ?_
  · change G.adj (vertex M long X (.inl 0)) (f M.route.a)=true
    rw [first_band]
    exact M.route.first
  change G.adj (vertex M long X (.inl 9)) (f M.route.b)=true
  rw [last_band]
  exact M.route.last

#print axioms no_multiple
#print axioms first_edge
#print axioms opposite_no_edge
end Erdos556External.C13CliqueSevenNearGeometry
