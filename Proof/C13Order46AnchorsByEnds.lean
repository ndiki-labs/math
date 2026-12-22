module
import all C13Order45MarkedSlotFee
import all C13Order45TuranReturn

/-! Christian Hissibini, private. The actual ends of a prescribed return
force an intermediate position at the appropriate distance to use only
one anchor, whenever the intermediate position has a contact. -/
namespace Erdos556External.C13Order46AnchorsByEnds

open RamseyC12 C12CliqueExteriorPaths C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13Order45AnchorProfile (Position vertex active sameAnchor)
open C13PartitionEdgeLedger (directed symmetric)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

def cost (k : Fin 3) (p i : Nat) : Nat :=
  if (Nat.ble (threshold k) i && Nat.blt i p) ||
      (Nat.ble (threshold k) (p-i) && Nat.blt (p-i) p) then 1 else clique k-1

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) :
    directed G (pathSet T) (cliqueSet T.vertices)≤∑ i : Position T,cost T.a T.route.length i.val := by
  classical
  let emb : Position T ↪ Fin n := ⟨vertex T,T.route.route.path.injective⟩
  let f (i : Position T) := (attachments G T.vertices (vertex T i)).card
  let first : Position T := 0
  let last : Position T := Fin.last T.route.length
  have onFirst : first∈active T :=
    (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeFirst) T
  have onLast : last∈active T :=
    (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeLast) T
  have rate (i : Position T) : f i≤cost T.a T.route.length i.val := by
    unfold cost
    split
    · rename_i short
      have firstLeg : C13Order45ChordRoutes.distance i.val first.val=i.val := by
        simp [first,C13Order45ChordRoutes.distance]
      have lastLeg : C13Order45ChordRoutes.distance i.val last.val=T.route.length-i.val := by
        unfold C13Order45ChordRoutes.distance last
        simp only [Fin.val_last]
        have hi := i.isLt
        omega
      have hit {j : Position T} (s : Nat)
          (exactLen : C13Order45ChordRoutes.distance i.val j.val=s)
          (fits : threshold T.a≤s ∧ s < T.route.length) :
          sameAnchor (none : Option (C13Order45AnchorProfile.Chord T)) i j=true := by
        unfold sameAnchor C13Order45AnchorProfile.lengths
        simp [exactLen,fits]
      rcases Bool.or_eq_true_iff.mp short with h|h
      · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp h
        exact C13Order45AnchorProfile.single T none onFirst
          (hit i.val firstLeg ⟨Nat.ble_eq.mp lo,Nat.blt_eq.mp hi⟩)
      obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp h
      exact C13Order45AnchorProfile.single T none onLast
        (hit (T.route.length-i.val) lastLeg ⟨Nat.ble_eq.mp lo,Nat.blt_eq.mp hi⟩)
    exact (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal (T.route.route.exterior i)
  rw [directed_rows,show pathSet T=Finset.univ.map emb from rfl,Finset.sum_map]
  have view : (∑ i : Position T,(row G (cliqueSet T.vertices) (emb i)).card)=∑ i : Position T,f i :=
    Finset.sum_congr rfl (fun i _=>
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T (emb i))
  rw [view]
  exact Finset.sum_le_sum (fun i _=>rate i)

theorem thirteen {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=12) :
    directed G (pathSet T) (cliqueSet T.vertices)≤22 := by
  apply (paid T).trans
  let tag : Fin 13 ≃ Position T := finCongr (by rw [length])
  rw [←Equiv.sum_comp tag (fun i : Position T=>cost T.a T.route.length i.val)]
  change (∑ i : Fin 13,cost T.a T.route.length i.val)≤22
  rw [length,five]
  decide +kernel

theorem fifteen {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=14) :
    directed G (pathSet T) (cliqueSet T.vertices)≤21 := by
  apply (paid T).trans
  let tag : Fin 15 ≃ Position T := finCongr (by rw [length])
  rw [←Equiv.sum_comp tag (fun i : Position T=>cost T.a T.route.length i.val)]
  change (∑ i : Fin 15,cost T.a T.route.length i.val)≤21
  rw [length,four]
  decide +kernel

theorem sixteen {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=15) :
    directed G (pathSet T) (cliqueSet T.vertices)≤22 := by
  apply (paid T).trans
  let tag : Fin 16 ≃ Position T := finCongr (by rw [length])
  rw [←Equiv.sum_comp tag (fun i : Position T=>cost T.a T.route.length i.val)]
  change (∑ i : Fin 16,cost T.a T.route.length i.val)≤22
  rw [length,five]
  decide +kernel

#print axioms paid
end Erdos556External.C13Order46AnchorsByEnds
