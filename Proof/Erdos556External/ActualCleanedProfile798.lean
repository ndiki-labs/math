module
import all Erdos556External.ActualJFrame798
import all Erdos556External.NoLargeClique798

/-! Private necessary candidate for ActualCoupledReturns798.recruit.
Christian Hissibini. Same actual sides, full cut, and labels of J.
No local elaboration, independent replay or admission claimed yet.
-/
namespace Erdos556External.ActualCleanedProfile798
open Erdos556 BipartiteLayerTransport DominantBudgetRecruitment
open ReserveWindow798
set_option autoImplicit false

noncomputable def witnesses {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {outside : List (Fin N)}
    (frame : CleanCut colour red green blue sides outside (CoreBudgetTail.cutoff m)) : List (Fin N) :=
  List.ofFn frame.labels

theorem bounds {N m : Nat} (lower : 798≤m) (upperM : m≤1322)
    {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {outside : List (Fin N)}
    (frame : CleanCut colour red green blue sides outside (CoreBudgetTail.cutoff m))
    (large : 147*m<25*(pool sides).length)
    (threshold : 32*(m*m)<9*(((pool sides).length-4*m)*((pool sides).length-4*m)))
    (sizes : ∀ i,(frame.clean i).length≤3*m+1) :
    (∀ i,minimumOrder m+134≤(frame.clean i).length) ∧
      (∀ i,LargeCliqueProfile798.sideLower m≤(frame.clean i).length) ∧
      (pool frame.clean).length≤6*m+2 ∧
      2*witnessOrder m-1≤(witnesses frame).length := by
  obtain ⟨rootBelow,_,_⟩ := profile_valid m lower upperM
  have rootLess : rootCandidate m<(pool sides).length-4*m := by
    apply Nat.lt_of_not_ge
    intro small
    have squared := Nat.mul_le_mul small small
    have cap := squared.trans rootBelow
    have scaled := Nat.mul_le_mul_left 9 cap
    have association : 32*m*m=32*(m*m) := by ring
    have division : 9*(32*m*m/9)≤32*(m*m) := by rw [association];omega
    omega
  have orderFloor : 4*m≤(pool sides).length := by omega
  have total := frame.totalLoss
  have left := sizes false
  have right := sizes true
  have cleanTotal : (pool frame.clean).length=(frame.clean false).length+(frame.clean true).length := by
    simp only [pool,List.length_append]
  have sideBounds : ∀ i,m+rootCandidate m-1≤(frame.clean i).length := by
    intro i
    cases i <;> omega
  have minimum : ∀ i,minimumOrder m+134≤(frame.clean i).length := by
    intro i
    have bound := sideBounds i
    unfold minimumOrder
    omega
  have cliqueSide : ∀ i,LargeCliqueProfile798.sideLower m≤(frame.clean i).length := sideBounds
  have many := frame.many
  have jSize : (witnesses frame).length=frame.order := by simp only [witnesses,List.length_ofFn]
  refine ⟨minimum,cliqueSide,by omega,?_⟩
  unfold witnessOrder CoreBudgetTail.cutoff at *
  omega

theorem clique_bounds {N m : Nat} (lower : 798≤m) (upperM : m≤1322)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (outside : List (Fin N))
    (frame : CleanCut colour red green blue sides outside (CoreBudgetTail.cutoff m))
    (sideSizes : ∀ i,LargeCliqueProfile798.sideLower m≤(frame.clean i).length)
    (many : 2*witnessOrder m-1≤(witnesses frame).length)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ side (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ frame.clean side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=c) → xs.length<SourceParityAttachments798.cliqueCeiling m := by
  have apart : ∀ side,∀ a∈frame.clean side,∀ b∈frame.clean (!side),a≠b := by
    have split := (List.nodup_append.mp frame.distinct).2.2
    intro side a ha b hb
    cases side
    · exact split a ha b hb
    · exact (split b hb a ha).symm
  have outsideJ : ∀ side,∀ w∈witnesses frame,∀ x∈frame.clean side++frame.clean (!side),w≠x := by
    intro side w hw x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    have member : x∈pool frame.clean := by
      cases side <;> rcases List.mem_append.mp hx with first|last
      · exact List.mem_append_left _ first
      · exact List.mem_append_right _ last
      · exact List.mem_append_right _ first
      · exact List.mem_append_left _ last
    exact (frame.outside x member j).symm
  have palettes : ∀ side,∀ x∈frame.clean side,∀ w∈witnesses frame,
      colour x w=red ∨ colour x w=green := by
    intro side x hx w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact frame.cutPalette side x hx j
  intro side xs c choice distinct subset clique
  apply Nat.lt_of_not_ge
  intro large
  rcases choice with first|last
  · exact NoLargeClique798.exclude_large_clique lower upperM (frame.clean side) (frame.clean (!side))
      (witnesses frame) (frame.eachDistinct side) (frame.eachDistinct (!side))
      (List.nodup_ofFn.mpr frame.injective) (apart side) (outsideJ side)
      (sideSizes side) (sideSizes (!side)) many colour symmetric red green different
      (frame.internalPalette side) (frame.internalPalette (!side)) (palettes side) (palettes (!side))
      cycleFree xs distinct subset (fun x hx y hy ne => (clique x hx y hy ne).trans first) large
  · exact NoLargeClique798.exclude_large_clique lower upperM (frame.clean side) (frame.clean (!side))
      (witnesses frame) (frame.eachDistinct side) (frame.eachDistinct (!side))
      (List.nodup_ofFn.mpr frame.injective) (apart side) (outsideJ side)
      (sideSizes side) (sideSizes (!side)) many colour symmetric green red different.symm
      (fun x hx y hy ne => (frame.internalPalette side x hx y hy ne).symm)
      (fun x hx y hy ne => (frame.internalPalette (!side) x hx y hy ne).symm)
      (fun x hx w hw => (palettes side x hx w hw).symm)
      (fun x hx w hw => (palettes (!side) x hx w hw).symm)
      cycleFree xs distinct subset (fun x hx y hy ne => (clique x hx y hy ne).trans last) large

#check bounds
#print axioms bounds
#check clique_bounds
#print axioms clique_bounds
end Erdos556External.ActualCleanedProfile798
