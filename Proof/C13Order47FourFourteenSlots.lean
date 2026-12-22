module
import all C13Order47LongLightCharge

namespace Erdos556External.C13Order47FourFourteenSlots

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior light)
open C13SmallCliqueEarGeometry (slots)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueExteriorCaps (cap paid)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13CliqueRestrictedEar
open C13SmallCliqueEarGeometry (witnessed separated)
open C13SmallCliqueMarkedBlocks (threshold)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

set_option maxRecDepth 32768

private def compatible (i j : Nat) : Prop :=
  i<j → j-i≠11 ∧ ¬(i+3≤j ∧ j-i≤14+2-threshold ((1 : Fin 3)))

private instance (i j : Nat) : Decidable (compatible i j) := by
  unfold compatible
  infer_instance

private def rows : Finset (Finset Nat) :=
  ((Finset.range (14+1)).powersetCard 4).filter
    (fun A=>∀ i∈A,∀ j∈A,compatible i j)

private def witnesses (i j : Nat) (r : Fin 5) : Prop :=
  i≠j ∧ 0<r.val ∧ r.val<clique ((1 : Fin 3)) ∧
    (14-C13Order45ChordRoutes.distance i j)+2+r.val+4+2=13

private instance (i j : Nat) (r : Fin 5) : Decidable (witnesses i j r) := by
  unfold witnesses
  infer_instance

private theorem table : ∀ A∈rows,∀ B∈rows,∃ i∈A,∃ j∈B,∃ r : Fin 5,witnesses i j r := by
  decide +kernel

private theorem belongs {n : Nat} {G : Graph n} (T : Triangular G)
    (length : T.route.length=14) (tag : T.a=1) (avoid : ¬G.ContainsCycle 13)
    {z : Fin n} (hz : z∈exterior T) {S : Finset Nat} (sub : S⊆slots T.route z) (size : S.card=4) :
    S∈rows := by
  classical
  have along : S⊆Finset.range (14+1) := by
    intro i hi
    obtain ⟨j,rfl,_⟩ := (witnessed T.route z i).mp (sub hi)
    exact Finset.mem_range.mpr (by have := j.isLt;omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨along,size⟩,?_⟩
  intro i hi j hj less
  refine ⟨(priorTuran% C13Order47LongContactPaths Erdos556External.C13Order47LongContactPaths.closeLine) T avoid hz (sub hi) (sub hj),?_⟩
  rintro ⟨gap,short⟩
  have outC := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz
  have outP := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz
  have bound := separated T.route outC outP (sub hi) (sub hj) gap
  have tagEq := congrArg threshold tag
  omega

theorem noReturn {n : Nat} {G : Graph n} (T : Triangular G)
    (length : T.route.length=14) (tag : T.a=1) (avoid : ¬G.ContainsCycle 13)
    {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (xSlots : 4≤(slots T.route x).card) (ySlots : 4≤(slots T.route y).card)
    (P : On (relation G) (4) x y (↑(exterior T) : Set (Fin n))) : False := by
  obtain ⟨A,subA,szA⟩ := Finset.exists_subset_card_eq xSlots
  obtain ⟨B,subB,szB⟩ := Finset.exists_subset_card_eq ySlots
  obtain ⟨i,hi,j,hj,r,ne,pos,room,total⟩ :=
    table A (belongs T length tag avoid hx subA szA) B (belongs T length tag avoid hy subB szB)
  obtain ⟨i,rfl,linkA⟩ := (witnessed T.route x i).mp (subA hi)
  obtain ⟨j,rfl,linkB⟩ := (witnessed T.route y j).mp (subB hj)
  obtain ⟨Q⟩ := (priorTuran% C13Order47LongContactPaths Erdos556External.C13Order47LongContactPaths.detour) T i j ne pos (tag.symm ▸ room)
  have apart : Disjoint (Set.range T.route.route.path.vertex∪Set.range T.vertices)
      (↑(exterior T) : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro z inside hz
    rcases inside with atLine|atCrown
    · exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.off_path) hz atLine
    exact (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) hz atCrown
  let reverse : On (relation G) (4) y x (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun k=>P.contained (Fin.rev k)⟩
  have size : ((T.route.length-C13Order45ChordRoutes.distance i.val j.val)+2+r.val)+1+4+1=13 := by
    omega
  exact avoid (size ▸ closes G (connect Q reverse apart ((relation G).symmetric linkB)) linkA)

#print axioms noReturn
end Erdos556External.C13Order47FourFourteenSlots
