module
import all Erdos556External.FiniteCutBridge
import all Erdos556.IndexedPaths

/-! Private #556 receiver bridge, Christian Hissibini.
r85, IMPAIRS-BLOC2-SEUIL-798.md / inherited recruitment:
the codegree306 graph on a supplied low-band family has independence <=2.
Its actual three-connected branch now produces a Hamiltonian witness order
with any two prescribed distinct ends. The family and three-connected branch
remain explicit: this is not yet the contradiction closing LowFamilyCap.
-/
namespace Erdos556External.WitnessHamilton798

open SimpleGraph Erdos556 Erdos556.LowBandStructure798
open Erdos556.CommonNeighbourPools Erdos556.ReserveWindow798
open scoped Classical

def codegreeGraph {N : Nat} (vertices : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) (threshold : Nat) : SimpleGraph (Fin N) where
  Adj := Strong vertices colour c threshold
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm,by rw [← common_symm vertices colour c u v]; exact h.2⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

theorem independenceTwo {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length) :
    ∀ S : Set {v : Fin N // v ∈ family},
      ((codegreeGraph vertices colour c 306).induce {v | v ∈ family}).IsIndepSet S → S.ncard ≤ 2 := by
  classical
  intro S independent
  let xs := S.toFinite.toFinset.toList
  let ys := xs.map Subtype.val
  have xsDistinct : xs.Nodup := Finset.nodup_toList _
  have ysDistinct : ys.Nodup := xsDistinct.map Subtype.val_injective
  have subset : ys ⊆ family := by
    intro v hv
    obtain ⟨v',_,rfl⟩ := List.mem_map.mp hv
    exact v'.property
  have noEdges : ∀ u ∈ ys, ∀ v ∈ ys, u ≠ v → ¬ (306 ≤ (common vertices colour c u v).length) := by
    intro u hu v hv different large
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
    have uS : u' ∈ S := by simpa [xs] using hu'
    have vS : v' ∈ S := by simpa [xs] using hv'
    exact independent uS vS (fun h => different (congrArg Subtype.val h)) ⟨different,large⟩
  have bound := (Erdos556.IncidenceBands.band_independence_798 m lower upper vertices family colour c band cutOrder).2
    ys subset ysDistinct noEdges
  have count : ys.length=S.ncard := by
    simp only [ys,List.length_map,xs,Finset.length_toList]
    exact (Set.ncard_eq_toFinset_card S).symm
  omega

theorem supportChain {V : Type u} (G : SimpleGraph V) {a b : V} (p : G.Walk a b) :
    Erdos556Splices.Chain G.Adj p.support := by
  induction p with
  | nil => exact .single _
  | @cons a b c edge p ih =>
    cases p with
    | nil => exact .cons edge (.single _)
    | cons next q => exact .cons edge ih

theorem mappedSupportChain {V : Type u} {W : Type v} (G : SimpleGraph V)
    (edge : W → W → Prop) (f : V → W) (preserves : ∀ u v, G.Adj u v → edge (f u) (f v))
    {a b : V} (p : G.Walk a b) :
    Erdos556Splices.Chain edge (p.support.map f) := by
  have chain := supportChain G p
  generalize p.support=vertices at chain ⊢
  induction chain with
  | nil => exact .nil
  | single x => exact .single _
  | @cons x y tail xy _ ih => exact .cons (preserves x y xy) ih

theorem hamiltonianWitnessOrder {N : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (distinct : family.Nodup)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour c u).length+740*m)
    (cutOrder : 2*(minimumOrder m+134) ≤ vertices.length)
    (connected : Erdos556.LowBandDichotomy798.ThreeConnected (Strong vertices colour c 306) family)
    (u v : Fin N) (hu : u ∈ family) (hv : v ∈ family) (different : u ≠ v) :
    ∃ order : List (Fin N), order.Perm family ∧
      Erdos556Splices.Simple (Strong vertices colour c 306) order ∧
      order.head?=some u ∧ order.getLast?=some v := by
  classical
  letI : DecidableEq {v : Fin N // v ∈ family} := fun a b => Classical.propDecidable (a=b)
  let G := codegreeGraph vertices colour c 306
  let H := G.induce {v | v ∈ family}
  have deletion := FiniteCutBridge.connectedAfterTwo_onFamily G family distinct connected
  have independence := independenceTwo m lower upper vertices family colour c band cutOrder
  obtain ⟨p,hp⟩ := Erdos556External.threeConnectedAlphaTwo H deletion independence
    ⟨u,hu⟩ ⟨v,hv⟩ (fun h => different (congrArg Subtype.val h))
  let order := p.support.map Subtype.val
  have supportDistinct := hp.isPath.support_nodup
  have orderDistinct : order.Nodup := supportDistinct.map Subtype.val_injective
  have orderPerm : order.Perm family := by
    apply List.perm_ext_iff_of_nodup orderDistinct distinct |>.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨x',_,rfl⟩ := List.mem_map.mp hx
      exact x'.property
    · intro hx
      exact List.mem_map.mpr ⟨⟨x,hx⟩,hp.mem_support _,rfl⟩
  refine ⟨order,orderPerm,⟨orderDistinct,?_⟩,?_,?_⟩
  · exact mappedSupportChain H (Strong vertices colour c 306) Subtype.val (fun _ _ h => h) p
  · change (p.support.map Subtype.val).head?=some u
    rw [List.head?_map,List.head?_eq_some_head p.support_ne_nil,p.head_support]
    rfl
  · change (p.support.map Subtype.val).getLast?=some v
    rw [List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]
    rfl

#check independenceTwo
#print axioms independenceTwo
#check hamiltonianWitnessOrder
#print axioms hamiltonianWitnessOrder

end Erdos556External.WitnessHamilton798
