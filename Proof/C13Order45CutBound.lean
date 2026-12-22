module
import all C13Order45CutPeel
import all C13Order45ReturnCounts

/-! Christian Hissibini, private. Couple the stopped cut budget with the
same nonempty alternating core when the degree test stops before its floor. -/
namespace Erdos556External.C13Order45CutBound

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (marked light exterior degree)
open C13SmallCliqueMarkedBlocks (threshold)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem actual {n : Nat} {G : Graph n} (T : Triangular G) (avoid : ¬G.ContainsCycle 13)
    (room : 2*(degree T.a-1)≤(marked T).card+(light T).card) :
    let d := degree T.a-1
    let width := (marked T).card+(light T).card
    directed G (marked T) (light T)≤
      max (d*(width-2*d)+d*d) (d*width+(light T).card-d*(d+1)) := by
  classical
  intro d width
  let M := marked T
  let L := light T
  rcases C13Order45CutPeel.expose G M L d room with paid|⟨P,positive⟩
  · exact paid.trans (Nat.le_max_left _ _)
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have split := apart.mono P.left_sub P.right_sub
  have supply : ∀ a : Fin 3,1≤degree a ∧ threshold a≤2*degree a ∧ 2*degree a≤10 := by decide +kernel
  obtain ⟨one,lower,upper⟩ := supply T.a
  have degreeEq : d+1=degree T.a := by dsimp [d];omega
  have nonemptyLeft : P.left.Nonempty := by
    by_contra! empty
    have zero : P.left.card=0 := by rw [empty];simp
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0<P.right.card)
    have enough := P.liveRight y hy
    have count : (row G P.left y).card≤P.left.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have rightCapacity : d+1≤P.left.card := by
    obtain ⟨x,hx⟩ := nonemptyLeft
    have multiple := P.liveLeft x hx
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0<(row G P.right x).card)
    have lower := P.liveRight y (Finset.mem_filter.mp hy).1
    exact lower.trans (Finset.card_le_card (Finset.filter_subset _ _))
  have noAlternating : C13SmallCliqueAlternatingCore.Free G P.left P.right (degree T.a) := by
    rintro x hx y hy ⟨Q⟩
    apply C13Order45ReturnCounts.noMarkedReturn T avoid lower upper (P.left_sub hx) (P.left_sub hy)
    refine ⟨⟨Q.path,?_⟩⟩
    intro i
    rcases Finset.mem_union.mp (Q.contained i) with left|right
    · exact (Finset.mem_filter.mp (P.left_sub left)).1
    exact Finset.sdiff_subset (P.right_sub right)
  have leftMin : ∀ x∈P.left,degree T.a≤(row G P.right x).card := by rw [←degreeEq];exact P.liveLeft
  have rightMin : ∀ x∈P.right,degree T.a≤(row G P.left x).card := by rw [←degreeEq];exact P.liveRight
  obtain ⟨_,_,_,invoice⟩ :=
    (earOld% C13SmallCliquePhysicalCut Erdos556External.C13SmallCliquePhysicalCut.count)
      one split noAlternating leftMin rightMin
  have bill := P.bill
  rw [invoice,←degreeEq,Nat.add_mul,Nat.one_mul] at bill
  have limit := Finset.card_le_card P.right_sub
  have charge := Nat.mul_le_mul_left d rightCapacity
  have total := Nat.mul_add d M.card L.card
  change d*width=d*M.card+d*L.card at total
  apply le_trans (b:=d*width+L.card-d*(d+1)) _ (Nat.le_max_right _ _)
  change directed G M L+d*P.left.card+d*P.right.card≤d*P.right.card+P.right.card+
    d*M.card+d*L.card at bill
  change directed G M L≤d*width+L.card-d*(d+1)
  omega

#print axioms actual
end Erdos556External.C13Order45CutBound
