module
import all OddSmallWitnessFrame
import all Erdos556External.OddFixedActualLayerStop188
namespace Erdos556External.OddSmallSelection
open Erdos556 BipartiteLayerTransport ActualBipartiteLayers
open SaturatedExterior ExteriorPartitionBudget OddFixedActualLayerStop188
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem shore {m : Nat} (large : 12≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (blue : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (S : Stop (m:=m) colour blue) : ∀ i,(S.sides i).length≤3*m := by
  classical
  obtain ⟨red,green,rg,rb,gb⟩ := UniformOddTail.palette blue
  let sides := S.sides
  let ext := exterior sides
  let Z := simpleDomain sides ext colour blue
  have split := List.nodup_append.mp S.distinct
  have layerDistinct : ∀ i,(sides i).Nodup := by
    intro i; cases i
    · exact split.1
    · exact split.2.1
  have layerApart : ∀ i,∀ x∈sides i,∀ y∈sides (!i),x≠y := by
    intro i x hx y hy
    cases i
    · exact split.2.2 x hx y hy
    · exact (split.2.2 y hy x hx).symm
  have layerIndependent := S.independent
  have room := S.room
  have cutCap := ActualLargeCutExclusion.order_bound (by omega : 6≤m)
    sides S.distinct colour symmetric blue layerIndependent S.paths (by omega)
    (Nat.le_refl _) cycleFree
    (ActualOddStableCap.stable_cap (by omega : 10≤m) (Nat.le_refl _)
      colour symmetric blue red green rb.symm gb.symm rg cycleFree)
  have extDistinct : ext.Nodup := (List.nodup_finRange _).filter _
  have extOutside : ∀ x∈ext,x∉pool sides :=
    fun x hx => ((DistinctRepresentatives.mem_available x (List.finRange _) _).mp hx).2
  obtain ⟨zDistinct,_,_,zOutside,zOneBlue⟩ := simple_domain_data (by omega : 2≤m)
    sides ext extDistinct layerApart extOutside colour symmetric blue S.paths (by omega) (Nat.le_refl _) cycleFree
  have total := (exterior_partition sides S.distinct).length_eq
  change (pool sides++ext).length=(List.finRange (8*m+1)).length at total
  simp only [List.length_append,List.length_finRange] at total
  have counted := (actual_partition sides ext colour blue).length_eq
  change (Z++multipleDomain sides ext colour blue).length=ext.length at counted
  simp only [List.length_append] at counted
  have few : (multipleDomain sides ext colour blue).length≤1 := S.few
  have zStock : m+5≤Z.length := by omega

  intro i
  by_contra! big
  have together : sides i++sides (!i) ⊆ pool sides := by
    intro x hx
    cases i <;> simp only [pool,Bool.not_true,Bool.not_false,List.mem_append] at hx ⊢
    · exact hx
    exact hx.symm
  exact OddSmallWitnessFrame.impossible large colour symmetric blue cycleFree
    (sides i) (sides (!i)) Z (layerDistinct i) (layerDistinct (!i)) zDistinct
    big (S.shoreLower (!i)) zStock (layerIndependent i) (layerIndependent (!i)) (layerApart i)
    (fun w hw ha=>zOutside _ hw (together ha))
    (fun w hw x hx y hy=>zOneBlue _ hw x (together hx) y (together hy))

#print axioms shore
end Erdos556External.OddSmallSelection
