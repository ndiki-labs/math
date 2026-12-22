module
import all C13Order46AnchorsByEnds
import all C13Order45AnchorProfile

/-! Christian Hissibini, private. Six maximal chords force each
active interior position to share at most one anchor with another
active position. Charge them to the two prescribed ends. -/
namespace Erdos556External.C13Order47FiveFifteenAnchors

open RamseyC12 C12CliqueExteriorPaths C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13Order45AnchorProfile (Position vertex active sameAnchor)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def tight (c : Nat) : Prop := c∈([9,10,11,17,18,25] : List Nat)
instance (c : Nat) : Decidable (tight c) := by unfold tight;infer_instance

private def raw : Nat → List Nat
  | 9 => [0, 2, 3, 4, 5, 6, 7, 14]
  | 10 => [0, 2, 3, 4, 5, 6, 13, 14]
  | 11 => [0, 2, 3, 4, 5, 12, 13, 14]
  | 17 => [0, 3, 4, 5, 6, 7, 8, 14]
  | 18 => [0, 3, 4, 5, 6, 7, 13, 14]
  | 25 => [0, 4, 5, 6, 7, 8, 9, 14]
  | _ => []

private def left (c : Nat) : Finset (Fin 16) :=
  ((raw c).map (fun j=>⟨j%16,Nat.mod_lt _ (by decide)⟩)).toFinset
private def right (c : Nat) : Finset (Fin 16) := (left c)ᶜ

private def blocks (c : Nat) (i j : Fin 16) : Bool :=
  (C13Order45MarkedSlotFee.lengthsAt (some (c/8,15-c%8)) i.val j.val).any
    (fun d=>decide (7≤d ∧ d<15))

private def star (c : Nat) (S : Finset (Fin 16)) (e : Fin 16) : Prop :=
  e∈S ∧ 4≤S.card ∧ ∀ i∈S, i≠e→blocks c i e=true ∧ blocks c e i=true

private instance (c : Nat) (S : Finset (Fin 16)) (e : Fin 16) : Decidable (star c S e) := by
  unfold star
  infer_instance

private theorem table : ∀ c : Fin 64,tight c.val→star c.val (left c.val) 0 ∧
    star c.val (right c.val) (Fin.last 15) := by decide +kernel

theorem pay {n : Nat} {G : Graph n} {T : Triangular G} (five : T.a=2) (length : T.route.length=15)
    (P : C13Order45MaxChord.Pick T) (chosen : tight P.code) :
    directed G (pathSet T) (cliqueSet T.vertices)≤16 := by
  classical
  let C := C13Order45MaxChord.actual P
  let cast : Fin 16 ≃ Position T := finCongr (by rw [length])
  let Fee (i : Position T) := (attachments G T.vertices (vertex T i)).card
  have tag {i : Fin 16} : (cast i).val=i.val := rfl
  have code := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
  obtain ⟨aStar,bStar⟩ := table ⟨P.code,code⟩ chosen
  have eq (i j : Fin 16) : sameAnchor (some C) (cast i) (cast j)=blocks P.code i j := by
    have atA : C.a.val=P.code/8 := C13Order45MaxChord.actualLeft P
    have atB : C.b.val=15-P.code%8 := (C13Order45MaxChord.actualRight P).trans (by rw [length])
    have thresholdEq : threshold T.a=7 := by rw [five];decide
    unfold sameAnchor blocks C13Order45AnchorProfile.lengths C13Order45MarkedSlotFee.lengthsAt
    simp only [tag,atA,atB,thresholdEq,length]
    rfl
  have always (i : Position T) : Fee i≤4 := by
    have upper := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal (T.route.route.exterior i)
    exact upper.trans_eq (show clique T.a-1=4 by rw [five];decide)
  have each {S : Finset (Fin 16)} {e : Fin 16} (base : star P.code S e) (activeEnd : cast e∈active T) :
      (∑ i∈S,Fee (cast i))≤S.card := by
    obtain ⟨inS,size,all⟩ := base
    by_cases some : ∃ i∈S.erase e,0<Fee (cast i)
    · obtain ⟨i,hi,pos⟩ := some
      obtain ⟨off,inS'⟩ := Finset.mem_erase.mp hi
      have activeI : cast i∈active T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩
      have root : Fee (cast e)≤1 :=
        C13Order45AnchorProfile.single T (some C) activeI ((eq e i).trans (all i inS' off).2)
      have rest (j : Fin 16) (hj : j∈S.erase e) : Fee (cast j)≤1 := by
        obtain ⟨ne,seen⟩ := Finset.mem_erase.mp hj
        exact C13Order45AnchorProfile.single T (some C) activeEnd ((eq j e).trans (all j seen ne).1)
      have total := Finset.sum_le_sum rest
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Finset.card_erase_of_mem inS] at total
      have split := Finset.sum_erase_add (s:=S) (a:=e) (fun i=>Fee (cast i)) inS
      omega
    have zeros : (∑ i∈S.erase e,Fee (cast i))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra ne
      exact some ⟨i,hi,Nat.pos_of_ne_zero ne⟩
    have split := Finset.sum_erase_add (s:=S) (a:=e) (fun i=>Fee (cast i)) inS
    have bound := always (cast e)
    omega
  have first : cast (0 : Fin 16)∈active T := by
    rw [show cast (0 : Fin 16)=0 from Fin.ext rfl]
    exact (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeFirst) T
  have last : cast (Fin.last 15)∈active T := by
    rw [show cast (Fin.last 15)=Fin.last T.route.length from Fin.ext length.symm]
    exact (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeLast) T
  have a := each aStar first
  have b := each bStar last
  let emb : Position T ↪ Fin n := ⟨vertex T,T.route.route.path.injective⟩
  rw [directed_rows,show pathSet T=Finset.univ.map emb from rfl,Finset.sum_map]
  have contacts : (∑ i : Position T,(row G (cliqueSet T.vertices) (emb i)).card)=∑ i : Position T,Fee i :=
    Finset.sum_congr rfl (fun i _=>
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T (emb i))
  rw [contacts,←Equiv.sum_comp cast Fee]
  have full : left P.code∪right P.code=Finset.univ := Finset.union_compl _
  have apart : Disjoint (left P.code) (right P.code) :=
    Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_compl.mp hy) hx)
  change (∑ i∈left P.code,Fee (cast i))≤(left P.code).card at a
  change (∑ i∈right P.code,Fee (cast i))≤(right P.code).card at b
  have seats := Finset.card_union_of_disjoint apart
  rw [full,Finset.card_univ,Fintype.card_fin] at seats
  rw [←full,Finset.sum_union apart]
  omega

#print axioms pay
end Erdos556External.C13Order47FiveFifteenAnchors
