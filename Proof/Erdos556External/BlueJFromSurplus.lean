module
import all Erdos556External.SaturatedExterior
import all Erdos556External.AcceptedDenseCore

/-! Private #556, Christian Hissibini.
r85 coupled-order source, "Conserver simultanément l'ordre de l'extérieur
et la somme des côtés". Actual simple exterior domain -> degree peeling
-> injective dense J -> two/three-edge routes -> one blue anchor -> actual
deletion. No J, minimum degree, simple attachments or clean cut is supplied
as a premise. The strict edge surplus and density-profile inequality are
still explicit; deriving these from the dominant colour budget remains OPEN.
-/
namespace Erdos556External.BlueJFromSurplus

open Erdos556 BipartiteLayerTransport SaturatedExterior

theorem recruit_J_and_clean {N m lower upper : Nat} (three : 3 ≤ m)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (cutDistinct : (pool sides).Nodup) (extDistinct : exterior.Nodup)
    (apart : ∀ i,∀ a ∈ sides i,∀ b ∈ sides (!i),a ≠ b)
    (outside : ∀ x ∈ exterior,x ∉ pool sides)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (blue : Fin 3)
    (paths : ExactPaths (fun x y => colour x y=blue) sides lower upper)
    (low : lower ≤ 2*m-4) (high : 2*m-1 ≤ upper)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour)
    (cutoff : Nat)
    (surplus : RamseyC9.deletionBudget cutoff (simpleDomain sides exterior colour blue).length <
      (RamseyC9.colourGraph colour symmetric blue).edgeCountIn (simpleDomain sides exterior colour blue))
    (denseProfile : exterior.length+2 < 2*(cutoff+1)) :
    ∃ (s : Nat) (labels : Fin s → Fin N) (banned clean : List (Fin N)),
      Function.Injective labels ∧ (∀ i,labels i ∈ exterior) ∧ cutoff+2 ≤ s ∧ s ≤ exterior.length ∧
      s+2 < 2*(cutoff+1) ∧
      (∀ i,cutoff+1 ≤ (DenseCorePaths.neighbours
        (fun a b => a ≠ b ∧ colour (labels a) (labels b)=blue) i).length) ∧
      banned.Nodup ∧ banned ⊆ pool sides ∧ banned.length ≤ 1 ∧
      clean=DistinctRepresentatives.available (pool sides) banned ∧ clean.Nodup ∧ clean ⊆ pool sides ∧
      (pool sides).length ≤ clean.length+1 ∧
      (∀ x ∈ clean,∀ i,x ≠ labels i) ∧
      ∀ x ∈ clean,∀ i,colour (labels i) x ≠ blue := by
  obtain ⟨hostDistinct,hostSubset,_,hostOutside,simple⟩ := simple_domain_data (by omega)
    sides exterior extDistinct apart outside colour symmetric blue paths (by omega) high cycleFree
  have hostBound := hostDistinct.length_le_of_subset hostSubset
  obtain ⟨s,labels,injective,inHost,many,size,dense,minimum⟩ :=
    AcceptedDenseCore.actual_indexed_core colour symmetric blue cutoff (simpleDomain sides exterior colour blue)
      hostDistinct surplus (by omega)
  have cutOutside : ∀ x ∈ pool sides,∀ i,x ≠ labels i := by
    intro x hx i same
    exact hostOutside (labels i) (inHost i) (same ▸ hx)
  have simpleAttachments : ∀ w a b,a ∈ pool sides → b ∈ pool sides →
      colour (labels w) a=blue → colour (labels w) b=blue → a=b := by
    intro w a b ha hb blueA blueB
    exact simple (labels w) (inHost w) a ha b hb blueA blueB
  let edge := fun a b : Fin s => a ≠ b ∧ colour (labels a) (labels b)=blue
  obtain ⟨banned,clean,banDistinct,banSubset,banSize,cleanEq,cleanDistinct,cleanSubset,cleanSize,blueFree⟩ :=
    LayerBlueAnchor.clean_to_J three colour symmetric blue sides cutDistinct paths low (by omega)
      labels injective cutOutside edge
      (fun {_ _} facts => ⟨facts.1.symm,(symmetric _ _).trans facts.2⟩)
      (fun _ facts => facts.1 rfl) (fun _ _ facts => facts.2) minimum dense simpleAttachments cycleFree
  exact ⟨s,labels,banned,clean,injective,fun i => hostSubset (inHost i),many,by omega,dense,minimum,
    banDistinct,banSubset,banSize,cleanEq,cleanDistinct,cleanSubset,cleanSize,
    fun x hx i => cutOutside x (cleanSubset hx) i,blueFree⟩

#check recruit_J_and_clean
#print axioms recruit_J_and_clean

end Erdos556External.BlueJFromSurplus
