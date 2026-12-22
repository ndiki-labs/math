module
import all C13Order47TriangleFourteenProfiles
import all C13Order45FourteenSlots

/-! Translate the profile selected by the active positions into joint
incidence bounds on the real graph and its marked exterior vertices. -/
namespace Erdos556External.C13Order47TriangleFourteenContacts

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueEarGeometry (slots witnessed)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C13Order45ReturnCounts (endpoints)
open C13Order45AnchorProfile (Chord Position vertex active blocks sameAnchor)
open C13Order47TriangleFourteenProfiles
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable def fee {n : Nat} {G : Graph n} (T : Triangular G) (z : Fin n) : Nat :=
  (attachments G T.vertices z).card+(slots T.route z).card

theorem actual {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=14) (avoid : ¬G.ContainsCycle 13)
    (c : Fin 65) (valid : c.val=64 ∨ C13Order45MaxChord.skip c.val≤7)
    (C : Option (Chord T)) (same : C.map (fun p=>(p.a.val,p.b.val))=address c.val)
    (anchor : directed G (pathSet T) (cliqueSet T.vertices)≤anchorBudget c.val) :
    ∃ i : Fin 9, let b := budget i
      17+chordBudget c.val+directed G (pathSet T) (cliqueSet T.vertices)≤b.fixed ∧
      (∀ z∈marked T,fee T z≤b.anyMark) ∧
      (∀ z∈endpoints G (exterior T) (marked T) b.q,fee T z≤b.reached) := by
  classical
  let cast : Fin 15 ≃ Position T := finCongr (by rw [length])
  let A : Finset (Fin 15) := Finset.univ.filter (fun i=>cast i∈active T)
  have defCast (i : Fin 15) : (cast i).val=i.val := rfl
  have atFirst : cast (0 : Fin 15)∈active T :=
    (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeFirst) T
  have atLast : cast (14 : Fin 15)∈active T := by
    rw [show cast (14 : Fin 15)=Fin.last T.route.length from Fin.ext length.symm]
    exact (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeLast) T
  obtain ⟨i,low,high,inLow,inHigh,test⟩ := covers c valid A
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,atFirst⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,atLast⟩)
  let b := budget i
  refine ⟨i,?_⟩
  have view (x y : Fin 15) : C13Order45AnchorProfile.lengths C (cast x) (cast y)=
      C13Order45MarkedSlotFee.lengthsAt (address c.val) x.val y.val := by
    rw [←same,←defCast x,←defCast y]
    cases C <;> rfl
  have parameter : threshold T.a=9 := by rw [tri];decide
  have arc (x y : Fin 15) : sameAnchor C (cast x) (cast y)=denied c.val 0 x y := by
    simp only [sameAnchor,denied,view,parameter,length,Nat.zero_add]
  have avoidSeat (x y : Fin 15) (q : Nat) :
      blocks C (cast x) (cast y) q=denied c.val (q+1) x y := by
    simp only [blocks,denied,view,parameter,length]
  have labelBound (z : Fin n) (outside : z∉Set.range T.vertices) : (attachments G T.vertices z).card≤2 := by
    have upper := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal outside
    exact upper.trans_eq (show clique T.a-1=2 by rw [tri];decide)
  have activeTag {j : Fin 15} (hj : j∈low) : cast j∈active T :=
    (Finset.mem_filter.mp (inLow hj)).2
  let weight (x : Fin 15) := (attachments G T.vertices (vertex T (cast x))).card
  have per (x : Fin 15) (_ : x∈high) : weight x≤price c.val low x := by
    unfold price
    split
    · rename_i hit
      obtain ⟨j,hj,bridge⟩ := hit
      exact C13Order45AnchorProfile.single T C (activeTag hj) ((arc x j).trans bridge)
    exact labelBound _ (T.route.route.exterior (cast x))
  have outsideZero (x : Fin 15) (_ : x∈Finset.univ) (hx : x∉high) : weight x=0 := by
    by_contra pos
    exact hx (inHigh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Nat.pos_of_ne_zero pos⟩⟩))
  have weighted := Finset.sum_le_sum per
  have reduced : (∑ x : Fin 15,weight x)=∑ x∈high,weight x :=
    (Finset.sum_subset (Finset.subset_univ _) outsideZero).symm
  have transfer : directed G (pathSet T) (cliqueSet T.vertices)=∑ x : Fin 15,weight x := by
    let emb : Position T ↪ Fin n := ⟨vertex T,T.route.route.path.injective⟩
    rw [directed_rows,show pathSet T=Finset.univ.map emb from rfl,Finset.sum_map]
    have convert : (∑ j : Position T,(row G (cliqueSet T.vertices) (emb j)).card)=
        ∑ j : Position T,(attachments G T.vertices (vertex T j)).card :=
      Finset.sum_congr rfl (fun j _=>
        (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T (emb j))
    rw [convert,←Equiv.sum_comp cast]
  have anchorJoint : directed G (pathSet T) (cliqueSet T.vertices)≤
      min (anchorBudget c.val) (∑ x∈high,price c.val low x) := by
    apply le_min anchor
    rw [transfer,reduced]
    exact weighted
  have upper {q : Nat} {y z : Fin n} (hy : y∈marked T) (hz : z∈marked T)
      (P : On (relation G) q y z (↑(exterior T) : Set (Fin n))) :
      fee T z≤2+min 4 (allows c.val low q).card := by
    have outside := (Finset.mem_filter.mp hz).1
    have fresh := (priorTuran% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) outside
    have core := labelBound z fresh
    have cap : (slots T.route z).card≤4 := C13Order45FourteenSlots.cap T (.inl tri) length outside avoid
    have subset : slots T.route z⊆(allows c.val low q).image Fin.val := by
      intro m hm
      obtain ⟨j,rfl,edge⟩ := (witnessed T.route z m).mp hm
      let k := cast.symm j
      have eq : cast k=j := cast.apply_symm_apply j
      refine Finset.mem_image.mpr ⟨k,?_,(defCast k).symm.trans (congrArg Fin.val eq)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      intro x hx
      have localEdge : (relation G).Adj z (vertex T (cast k)) := by rw [eq];exact edge
      have checks := C13Order45AnchorProfile.markedAllowed T C hy hz P (cast k) localEdge
        (cast x) (activeTag hx)
      exact ⟨(avoidSeat k x 0).symm ▸ checks.1,(avoidSeat k x q).symm ▸ checks.2⟩
    have number := (Finset.card_le_card subset).trans Finset.card_image_le
    exact Nat.add_le_add core (le_min cap number)
  refine ⟨(Nat.add_le_add_left anchorJoint _).trans test.1,?_,?_⟩
  · intro z hz
    let point : On (relation G) 0 z z (↑(exterior T) : Set (Fin n)) :=
      ⟨RamseyC9.Graph.SimplePath.single (relation G) z,fun _=>(Finset.mem_filter.mp hz).1⟩
    exact (upper hz hz point).trans test.2.1
  intro z hz
  obtain ⟨mark,y,hy,⟨P⟩⟩ := Finset.mem_filter.mp hz
  let reverse : On (relation G) b.q y z (↑(exterior T) : Set (Fin n)) :=
    ⟨P.path.reverse,fun j=>P.contained (Fin.rev j)⟩
  exact (upper hy mark reverse).trans test.2.2

#print axioms actual
end Erdos556External.C13Order47TriangleFourteenContacts
