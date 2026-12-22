module
import Mathlib.Data.Finset.Basic
public meta import Lean.PrivateName
import all C13SixHighMarked

/-! Christian Hissibini, private. Peel a physical light side while
paying each removed row, then extend an actual marked-to-core edge
to many light endpoints of short returns. -/
namespace Erdos556External.C13SixLightCoreReturns

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixOffRows C13SixChordRowLimits
open C12ShortCircumference (relation)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "lightCoreSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "lightCoreExtend%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixMarkedEdges
    `Erdos556External.C13CliqueSixMarkedEdges.tip_new))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

structure Core (G : Graph n) (L : Finset (Fin n)) (d : Nat) where
  vertices : Finset (Fin n)
  sub : vertices⊆L
  minDegree : ∀ x∈vertices,d≤(row G vertices x).card
  paid : G.edgeCountIn L.toList≤G.edgeCountIn vertices.toList+(d-1)*(L.card-vertices.card)

theorem recruit (G : Graph n) (L : Finset (Fin n)) (d : Nat) :
    Nonempty (Core G L d) := by
  classical
  refine Finset.strongInductionOn (p:=fun L=>Nonempty (Core G L d)) L ?_
  intro S ih
  by_cases low : ∃ x∈S,(row G S x).card<d
  · obtain ⟨x,xS,degree⟩ := low
    let T := S.erase x
    have subT : T⊆S := Finset.erase_subset _ _
    obtain ⟨D⟩ := ih T (Finset.erase_ssubset xS)
    have split : Disjoint ({x} : Finset (Fin n)) T := Finset.disjoint_left.mpr (by
      intro y hy h
      obtain rfl := Finset.mem_singleton.mp hy
      exact (Finset.notMem_erase _ _) h)
    have cover : ({x} : Finset (Fin n))∪T=S := by rw [Finset.singleton_union];exact Finset.insert_erase xS
    have located := (lightCoreSplit%) G {x} T split
    rw [cover,directed_rows,Finset.sum_singleton] at located
    have single : G.edgeCountIn ({x} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    have rowLe : (row G T x).card≤(row G S x).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ subT)
    have cardT : T.card+1=S.card := Finset.card_erase_add_one xS
    have fit := Finset.card_le_card D.sub
    have gap : S.card-D.vertices.card=(T.card-D.vertices.card)+1 := by omega
    refine ⟨⟨D.vertices,D.sub.trans subT,D.minDegree,?_⟩⟩
    rw [gap,Nat.mul_add,Nat.mul_one]
    have paid := D.paid
    omega
  push Not at low
  exact ⟨⟨S,Finset.Subset.refl _,low,by simp⟩⟩

theorem outer_bound {L : Finset (Fin n)} {d : Nat} (D : Core G L d)
    (fit : L.card≤31) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn L.toList≤cap D.vertices.card+(d-1)*(L.card-D.vertices.card) ∧
      (D.vertices.card=0 ∨ d+1≤D.vertices.card) := by
  have small := Finset.card_le_card D.sub
  have budget := C13CliqueSixRemainder.paid G D.vertices (small.trans fit) avoid
  refine ⟨D.paid.trans (Nat.add_le_add_right budget _),?_⟩
  by_cases empty : D.vertices=∅
  · simp [empty]
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have included : row G D.vertices x⊆D.vertices.erase x := by
    intro z hz
    obtain ⟨zD,edge⟩ := Finset.mem_filter.mp hz
    have diff : z≠x := by rintro rfl;simp [G.loopless] at edge
    exact Finset.mem_erase.mpr ⟨diff,zD⟩
  have degree := D.minDegree x hx
  have spare := Finset.card_le_card included
  rw [Finset.card_erase_of_mem hx] at spare
  have pos := Finset.card_pos.mpr (show D.vertices.Nonempty from ⟨x,hx⟩)
  omega

private theorem live {H L : Finset (Fin n)} {d : Nat} (D : Core G L d)
    (touch : H.card*(L.card-D.vertices.card)<directed G H L) :
    ∃ x∈H,∃ y∈D.vertices,G.adj x y=true := by
  classical
  let R := L\D.vertices
  have apart : Disjoint D.vertices R := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have cover : D.vertices∪R=L := Finset.union_sdiff_of_subset D.sub
  have rSize : R.card=L.card-D.vertices.card := Finset.card_sdiff_of_subset D.sub
  have each (x : Fin n) :
      (row G L x).card=(row G D.vertices x).card+(row G R x).card := by
    have partition : row G L x=row G D.vertices x∪row G R x := by
      calc
        row G L x = row G (D.vertices∪R) x := (congrArg (fun S=>row G S x) cover).symm
        _ = row G D.vertices x∪row G R x := by unfold row;rw [Finset.filter_union]
    have apartRow : Disjoint (row G D.vertices x) (row G R x) :=
      apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [partition,Finset.card_union_of_disjoint apartRow]
  by_contra! no
  have bound (x : Fin n) (hx : x∈H) : (row G L x).card≤R.card := by
    have e : row G D.vertices x=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y membership
      obtain ⟨yD,edge⟩ := Finset.mem_filter.mp membership
      exact no x hx y yD edge
    rw [each,e,Finset.card_empty,Nat.zero_add]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have total := Finset.sum_le_sum (s:=H) bound
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,rSize] at total
  omega

private theorem next {W D : Finset (Fin n)} {x y : Fin n} {d j : Nat}
    (sub : D⊆W) (xD : x∉D) (yD : y∈D) (minimum : d≤(row G D y).card)
    (pos : 1≤j) (P : On (relation G) j x y (↑W : Set (Fin n))) :
    ∃ A⊆D,d-(j-1)≤A.card ∧ ∀ z∈A,Nonempty (On (relation G) (j+1) x z (↑W : Set (Fin n))) := by
  classical
  let k : Fin (j+1) ↪ Fin n := ⟨P.path.vertex,P.path.injective⟩
  let used := Finset.univ.map k
  have xUsed : x∈used := Finset.mem_map.mpr ⟨0,Finset.mem_univ _,P.path.first⟩
  have yUsed : y∈used := Finset.mem_map.mpr ⟨Fin.last j,Finset.mem_univ _,P.path.last⟩
  have distinct : x≠y := by
    intro eq
    have value := congrArg Fin.val (P.path.injective (P.path.first.trans (eq.trans P.path.last.symm)))
    change 0=j at value
    omega
  let B := (used.erase x).erase y
  have cardB : B.card=j-1 := by
    have yRest : y∈used.erase x := Finset.mem_erase.mpr ⟨distinct.symm,yUsed⟩
    rw [Finset.card_erase_of_mem yRest,Finset.card_erase_of_mem xUsed,Finset.card_map,Finset.card_univ,Fintype.card_fin]
    omega
  let A := row G D y\B
  have included : A⊆D := fun _ h=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have cardA : d-(j-1)≤A.card := by
    have balance := Finset.card_inter_add_card_sdiff (row G D y) B
    have soMany := Finset.card_le_card (Finset.inter_subset_right : row G D y∩B⊆B)
    change (row G D y∩B).card+A.card=(row G D y).card at balance
    omega
  refine ⟨A,included,cardA,?_⟩
  intro z hz
  obtain ⟨link,banned⟩ := Finset.mem_sdiff.mp hz
  obtain ⟨zD,edge⟩ := Finset.mem_filter.mp link
  have zx : z≠x := fun e=>xD (e ▸ zD)
  have zy : z≠y := by rintro rfl;simp [G.loopless] at edge
  have fresh : z∉Set.range P.path.vertex := by
    rintro ⟨i,eq⟩
    exact banned (Finset.mem_erase.mpr ⟨zy,Finset.mem_erase.mpr ⟨zx,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩⟩⟩)
  exact (lightCoreExtend%) P (sub zD) fresh edge

theorem endpoints (M : Shortest G f 6) (W : Finset (Fin n))
    {d : Nat} (D : Core G (W\marked G f W) d)
    (touch : (marked G f W).card*((W\marked G f W).card-D.vertices.card)<
      directed G (marked G f W) (W\marked G f W))
    (k : Fin 5) (two : 2≤k.val) (room : k.val-1≤d) :
    ∃ A⊆W\marked G f W,d-(k.val-2)≤A.card ∧
      ∀ z∈A,∃ x∈marked G f W,Nonempty (On (relation G) k.val z x (↑W : Set (Fin n))) := by
  classical
  let H := marked G f W
  have hW : H⊆W := Finset.filter_subset _ _
  have dW : D.vertices⊆W := D.sub.trans Finset.sdiff_subset
  obtain ⟨x,xH,y,yD,edge⟩ := live D touch
  have xD : x∉D.vertices := fun h=>(Finset.mem_sdiff.mp (D.sub h)).2 xH
  have diff : y≠x := fun eq=>xD (eq ▸ yD)
  let zero : On (relation G) 0 x x (↑W : Set (Fin n)) :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) x,fun _=>hW xH⟩
  have seed : Nonempty (On (relation G) 1 x y (↑W : Set (Fin n))) :=
    (lightCoreExtend%) zero (dW yD) (by simpa [zero,RamseyC9.Graph.SimplePath.single] using diff) edge
  have routePrefix : ∀ j,1≤j→j≤d→∃ y∈D.vertices,Nonempty (On (relation G) j x y (↑W : Set (Fin n))) := by
    intro j
    induction j with
    | zero => intro impossible;omega
    | succ j ih =>
      intro pos stock
      by_cases first : j=0
      · subst j
        exact ⟨y,yD,seed⟩
      obtain ⟨a,aD,⟨P⟩⟩ := ih (by omega) (by omega)
      obtain ⟨A,aSub,aSize,paths⟩ := next dW xD aD (D.minDegree a aD) (by omega) P
      obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<A.card by omega)
      exact ⟨b,aSub hb,paths b hb⟩
  obtain ⟨a,aD,⟨P⟩⟩ := routePrefix (k.val-1) (by omega) room
  obtain ⟨A,aSub,aSize,paths⟩ := next dW xD aD (D.minDegree a aD) (by omega) P
  have lens : k.val-1+1=k.val := by omega
  refine ⟨A,aSub.trans D.sub,by omega,?_⟩
  intro z hz
  obtain ⟨Q⟩ := lens ▸ paths z hz
  exact ⟨x,xH,⟨⟨Q.path.reverse,fun i=>by simpa only [RamseyC9.Graph.SimplePath.reverse] using Q.contained i.rev⟩⟩⟩

#print axioms recruit
#print axioms outer_bound
#print axioms endpoints
end Erdos556External.C13SixLightCoreReturns
