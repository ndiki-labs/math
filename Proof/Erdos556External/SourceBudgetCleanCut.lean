module
import all Erdos556External.BlueJFromSurplus
import all Erdos556External.CleanedBluePalette
import all Erdos556External.PeelingBudgetIdentity

/-! Private #556, Christian Hissibini.
r85 coupled-order source: recruit J from the exact r*n-binomial(r+1,2)
surplus on the actual simple exterior domain, and obtain the actual two
red-green sides by deleting at most ONE anchor. Neither J nor its degree,
simple attachments, the unique anchor, or cleaned palettes is an input.
The source edge surplus/profile and initial paths still require upstream
proof; no arbitrary-colouring result is claimed by this consumer.
-/
namespace Erdos556External.SourceBudgetCleanCut

open Erdos556 BipartiteLayerTransport SaturatedExterior

theorem recruit_clean_cut {N m lower upper : Nat} (three : 3 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (cutDistinct : (pool sides).Nodup) (extDistinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red ≠ green) (rb : red ≠ blue) (gb : green ≠ blue)
    (independent : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y ≠ blue)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-4) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (cutoff : Nat) (profileCutoff : cutoff ≤ (simpleDomain sides exterior colour blue).length)
    (surplus : cutoff*(simpleDomain sides exterior colour blue).length-cutoff*(cutoff+1)/2 <
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn (simpleDomain sides exterior colour blue))
    (denseProfile : exterior.length+2 < 2*(cutoff+1)) :
    ∃ (s : Nat) (labels : Fin s → Fin N) (banned : List (Fin N)) (clean : Bool → List (Fin N)),
      Function.Injective labels ∧ (∀ i,labels i ∈ exterior) ∧ cutoff+2 ≤ s ∧ s ≤ exterior.length ∧
      s+2 < 2*(cutoff+1) ∧
      (∀ i,cutoff+1 ≤ (DenseCorePaths.neighbours
        (fun a b => a ≠ b ∧ colour (labels a) (labels b)=blue) i).length) ∧
      banned.Nodup ∧ banned ⊆ pool sides ∧ banned.length ≤ 1 ∧
      (∀ i,clean i=DistinctRepresentatives.available (sides i) banned) ∧
      (∀ i,(clean i).Nodup) ∧ (pool clean).Nodup ∧ (∀ i,clean i ⊆ sides i) ∧
      (∀ i,(sides i).length ≤ (clean i).length+1) ∧
      (pool sides).length ≤ (pool clean).length+1 ∧
      (∀ x ∈ pool clean,∀ i,x ≠ labels i) ∧
      (∀ i,∀ x ∈ clean i,∀ y ∈ clean i,x ≠ y → colour x y=red ∨ colour x y=green) ∧
      ∀ i,∀ x ∈ clean i,∀ j,colour x (labels j)=red ∨ colour x (labels j)=green := by
  have recursiveSurplus : RamseyC9.deletionBudget cutoff (simpleDomain sides exterior colour blue).length <
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn (simpleDomain sides exterior colour blue) := by
    rw [PeelingBudgetIdentity.budget_formula cutoff _ profileCutoff]
    exact surplus
  obtain ⟨s,labels,banned,domain,inj,inExt,many,size,dense,minimum,
    banDistinct,banSubset,banSize,domainEq,_,_,_,disjoint,blueFree⟩ :=
      BlueJFromSurplus.recruit_J_and_clean three sides exterior cutDistinct extDistinct apart outside
        colour symmetric blue paths low high cycleFree cutoff recursiveSurplus denseProfile
  let clean := fun i => DistinctRepresentatives.available (sides i) banned
  obtain ⟨cleanDistinct,cleanSubset,sideLoss,totalLoss,fullEq,fullDistinct⟩ :=
    CleanedBluePalette.clean_side_data sides cutDistinct banned banSize
  have blueFree' : ∀ x ∈ DistinctRepresentatives.available (pool sides) banned,∀ j,
      colour x (labels j) ≠ blue := by
    intro x hx j same
    have member : x ∈ domain := domainEq.symm ▸ hx
    exact blueFree x member j ((symmetric _ _).trans same)
  obtain ⟨internal,cut⟩ := CleanedBluePalette.cleaned_palettes sides banned labels colour
    red green blue rg rb gb independent blueFree'
  refine ⟨s,labels,banned,clean,inj,inExt,many,size,dense,minimum,banDistinct,banSubset,banSize,
    fun _ => rfl,cleanDistinct,fullDistinct,cleanSubset,sideLoss,totalLoss,?_,internal,cut⟩
  intro x hx j
  have member : x ∈ domain := domainEq.symm ▸ (fullEq ▸ hx)
  exact disjoint x member j

#check recruit_clean_cut
#print axioms recruit_clean_cut

end Erdos556External.SourceBudgetCleanCut
