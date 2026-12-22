module
import all C13Order45MarkedSlotFee
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Eight disjoint pairs of positions in the
actual return give the necessary extra debit for the seven chord positions
at the boundary of the order-46 budget. -/
namespace Erdos556External.C13Order46TriangleFifteenAnchors

open RamseyC12 C12CliqueExteriorPaths C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13PartitionEdgeLedger (directed)
open C13Order45AnchorProfile (Position vertex active sameAnchor)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def tight (code : Nat) : Prop := code∈([13,19,20,26,27,34,41] : List Nat)

instance (code : Nat) : Decidable (tight code) := by unfold tight;infer_instance

private def raw (c : Nat) : Array (Nat × Nat) :=
  if c=13 then #[(0,2),(1,10),(3,4),(5,14),(6,13),(7,12),(8,11),(9,15)]
  else if c=19 then #[(0,3),(1,4),(2,11),(5,6),(7,15),(8,14),(9,13),(10,12)]
  else if c=20 then #[(0,3),(1,4),(2,11),(5,6),(7,14),(8,13),(9,12),(10,15)]
  else if c=26 then #[(0,4),(1,5),(2,6),(3,12),(7,8),(9,15),(10,14),(11,13)]
  else if c=27 then #[(0,4),(1,5),(2,11),(3,12),(6,7),(8,15),(9,14),(10,13)]
  else if c=34 then #[(0,5),(1,6),(2,7),(3,12),(4,13),(8,9),(10,15),(11,14)]
  else #[(0,6),(1,7),(2,8),(3,13),(4,14),(5,15),(9,10),(11,12)]

private def position (code : Nat) (ij : Fin 8 × Fin 2) : Fin 16 :=
  let pair := (raw code)[ij.1.val]?.getD (0,0)
  ⟨(if ij.2=0 then pair.1 else pair.2)%16,Nat.mod_lt _ (by decide)⟩

private def blocked (code : Nat) (i j : Fin 16) : Bool :=
  (C13Order45MarkedSlotFee.lengthsAt (some (code/8,15-code%8)) i.val j.val).any
    (fun d=>decide (9≤d ∧ d<15))

private theorem checked : ∀ c : Fin 64,tight c.val →
    Function.Injective (position c.val) ∧ ∀ i : Fin 8,
      blocked c.val (position c.val (i,0)) (position c.val (i,1))=true ∧
      blocked c.val (position c.val (i,1)) (position c.val (i,0))=true := by decide +kernel

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0) (length : T.route.length=15)
    (P : C13Order45MaxChord.Pick T) (chosen : tight P.code) :
    directed G (pathSet T) (cliqueSet T.vertices)≤16 := by
  classical
  let C := C13Order45MaxChord.actual P
  let cast : Fin 16 ≃ Position T := finCongr (by rw [length])
  let Fee (i : Position T) := (attachments G T.vertices (vertex T i)).card
  have tag {i : Fin 16} : (cast i).val=i.val := rfl
  have code := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  obtain ⟨once,pairs⟩ := checked ⟨P.code,code⟩ chosen
  change Function.Injective (position P.code) at once
  have bijective := Fintype.bijective_iff_injective_and_card (f:=position P.code)
  let matchUp : Fin 8 × Fin 2 ≃ Fin 16 := Equiv.ofBijective (position P.code)
    (bijective.mpr ⟨once,by simp⟩)
  let numbering := matchUp.trans cast
  let f (ij : Fin 8 × Fin 2) : Position T := cast (position P.code ij)
  have eq (i j : Fin 16) : sameAnchor (some C) (cast i) (cast j)=blocked P.code i j := by
    have atA : C.a.val=P.code/8 := C13Order45MaxChord.actualLeft P
    have atB : C.b.val=15-P.code%8 := (C13Order45MaxChord.actualRight P).trans (by rw [length])
    have thresholdEq : threshold T.a=9 := by rw [tri];decide
    unfold sameAnchor blocked C13Order45AnchorProfile.lengths C13Order45MarkedSlotFee.lengthsAt
    simp only [tag,atA,atB,thresholdEq,length]
    rfl
  have always (i : Position T) : Fee i≤2 := by
    have upper := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal (T.route.route.exterior i)
    exact upper.trans_eq (show clique T.a-1=2 by rw [tri];decide)
  have pairFee (i : Fin 8) : Fee (f (i,0))+Fee (f (i,1))≤2 := by
    by_cases left : 0<Fee (f (i,0))
    · by_cases right : 0<Fee (f (i,1))
      · have lAt : f (i,0)∈active T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,left⟩
        have rAt : f (i,1)∈active T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,right⟩
        have smallL := C13Order45AnchorProfile.single T (some C) rAt
          ((eq (position P.code (i,0)) (position P.code (i,1))).trans (pairs i).1)
        have smallR := C13Order45AnchorProfile.single T (some C) lAt
          ((eq (position P.code (i,1)) (position P.code (i,0))).trans (pairs i).2)
        change Fee (f (i,0))≤1 at smallL
        change Fee (f (i,1))≤1 at smallR
        omega
      have := always (f (i,0))
      omega
    have := always (f (i,1))
    omega
  let emb : Position T ↪ Fin n := ⟨vertex T,T.route.route.path.injective⟩
  rw [directed_rows,show pathSet T=Finset.univ.map emb from rfl,Finset.sum_map]
  have contacts : (∑ i : Position T,(row G (cliqueSet T.vertices) (emb i)).card)=∑ i : Position T,Fee i :=
    Finset.sum_congr rfl (fun i _=>
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T (emb i))
  rw [contacts,←Equiv.sum_comp numbering Fee,Fintype.sum_prod_type]
  have byRows := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 8))) (fun i _=>pairFee i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at byRows
  change (∑ i : Fin 8,∑ j : Fin 2,Fee (f (i,j)))≤16
  have two : (Finset.univ : Finset (Fin 2))={0,1} := by decide
  simpa [two] using byRows

#print axioms paid
end Erdos556External.C13Order46TriangleFifteenAnchors
