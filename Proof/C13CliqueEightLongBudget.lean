module
public meta import Lean.PrivateName
import all C13CliqueEightShortBudget
import all C13CliqueEightBonusLedger
import all C13CliqueEightMarkedCut
import all C13CliqueEightMarkedRemainder
import all C13CliqueEightRemainder

/-! Christian Hissibini, private. The shortest long return and its
actual marked, light, and bonus vertices in the dense block. -/
namespace Erdos556External.C13CliqueEightLongBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueNineShortBudget C13CliqueEightLongRows C13CliqueTenRowLedger
open C13CliqueEightAttachmentCharge (bound mono paid)
open C13CliqueEightPathContacts (ends)
open C13CliqueEightBonusLedger (bonus)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

abbrev cap := C13CliqueEightRemainder.cap

macro "c8Split%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

private theorem finite_gap : ∀ b : Fin 50,38 ≤ b.val →
    ∀ u : Fin 30,u.val+12 ≤ b.val-8 → ∀ h : Fin 30,h.val ≤ u.val →
    ∀ k : Fin 30,k.val ≤ u.val-h.val → ∀ j : Fin 3,
      41+(b.val-8)+2*u.val+
        min (cap u.val) (cap (u.val-h.val)+2*h.val+2*(u.val-h.val-k.val)+h.val)+
        bound (h.val+j.val)+k.val+2 < C13OddRimBudget.manuscriptFloor b.val+2*j.val := by
  decide +kernel

theorem excludes {n : Nat} (G : Graph n) (lo : 38 ≤ n) (hi : n ≤ 49)
    (dense : C13OddRimBudget.manuscriptFloor n ≤ G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (f : Fin 8 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noNine : ¬∃ g : Fin 9 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 4) : False := by
  classical
  let K := cliqueSet f
  let R := Kᶜ
  let P := pathSet M
  let W := R \ P
  let label (z : Fin n) := (attachments G f z).card
  let H := W.filter (fun z=>2 ≤ label z)
  let L := W \ H
  have long := C13CliqueEightLongGeometry.length G f clique avoid M
  have outside (x : Fin n) (hx : x∈R) : x∉Set.range f := by
    simpa [R,K,in_clique] using hx
  have pR : P⊆R := by
    intro x hx
    obtain ⟨i,rfl⟩ := (in_path M x).mp hx
    exact Finset.mem_compl.mpr (fun hit=>
      M.route.exterior i ((in_clique f _).mp hit))
  have wR : W⊆R := Finset.sdiff_subset
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have pW : Disjoint P W := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have hL : Disjoint H L := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have offPartition : H∪L=W := Finset.union_sdiff_of_subset hW
  have extPartition : P∪W=R := Finset.union_sdiff_of_subset pR
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have whole : K∪R=Finset.univ := Finset.union_compl _
  have kSize : K.card=8 := by simp [K,cliqueSet]
  have rSize : R.card+8=n := by
    rw [Finset.card_compl,Fintype.card_fin,kSize]
    omega
  have pSize : P.card=M.length+1 := by simp [P,pathSet]
  have wSize : W.card+M.length+1=R.card := by
    have s := Finset.card_union_of_disjoint pW
    rw [extPartition,pSize] at s
    omega
  have lSize : L.card=W.card-H.card := by
    have s := Finset.card_union_of_disjoint hL
    rw [offPartition] at s
    omega
  have hSize := Finset.card_le_card hW
  have tally := (c8Split%) G K R kR
  rw [whole] at tally
  have full : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    apply G.edgeCountIn_perm
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr (by simp)
  rw [full,symmetric G K R] at tally
  have outTally := (c8Split%) G P W pW
  rw [extPartition,symmetric G P W] at outTally
  have remTally := (c8Split%) G H L hL
  rw [offPartition,symmetric G H L] at remTally
  have inside : G.edgeCountIn K.toList ≤ 28 := by
    have edges := edges_cap G K
    rw [kSize] at edges
    exact edges.trans (by decide +kernel)
  have pathEdges := path_edges M long (by omega)
  change G.edgeCountIn P.toList ≤ M.length+6 at pathEdges
  have pathFirst := C13CliqueEightPathContacts.paid M long
  change (P.filter (fun z=>0 < label z)).card ≤ 8-2*ends M at pathFirst
  have pathMarked := C13CliqueEightPathContacts.marked_ends M long
  change (P.filter (fun z=>2 ≤ label z)).card ≤ ends M at pathMarked
  have countedEnds := C13CliqueEightPathContacts.end_count M
  have filterCard (test : Fin n→Prop) [DecidablePred test] :
      (R.filter test).card=(P.filter test).card+(W.filter test).card := by
    rw [←extPartition,Finset.filter_union]
    exact Finset.card_union_of_disjoint (pW.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have markedTotal := filterCard (fun z=>2 ≤ label z)
  change (R.filter (fun z=>2 ≤ label z)).card=(P.filter _).card+H.card at markedTotal
  have firstTotal := filterCard (fun z=>0 < label z)
  have bill := paid G f R outside clique noNine avoid
  change directed G R K ≤ (R.filter (fun z=>0 < label z)).card+
    bound (R.filter (fun z=>2 ≤ label z)).card at bill
  have surplus := mono (show (R.filter (fun z=>2 ≤ label z)).card ≤ H.card+ends M by omega)
  have outW (x : Fin n) (hx : x∈W) := outside x (wR hx)
  have off (x : Fin n) (hx : x∈W) : x∉Set.range M.route.path.vertex :=
    fun hit=>(Finset.mem_sdiff.mp hx).2 ((in_path M x).mpr hit)
  let B := bonus M W
  let T := L \ B
  have offCharge := C13CliqueEightBonusLedger.paid M long clique avoid W outW off
  change directed G W P+(W.filter (fun z=>0 < label z)).card ≤ 3*W.card+B.card+2 at offCharge
  have bonusW : B⊆W := Finset.filter_subset _ _
  have lIncl : B⊆L := by
    intro z hz
    have wz := bonusW hz
    have few := C13CliqueEightBonusLedger.not_marked M long (outW z wz) (off z wz) hz
    exact Finset.mem_sdiff.mpr ⟨wz,fun h=>by have many := (Finset.mem_filter.mp h).2;change 2 ≤ (attachments G f z).card at many;omega⟩
  have bonusSize := Finset.card_le_card lIncl
  have splitL : B∪T=L := Finset.union_sdiff_of_subset lIncl
  have sep : Disjoint B T := Finset.disjoint_left.mpr (fun _ hz hw=>(Finset.mem_sdiff.mp hw).2 hz)
  have noEdges : directed G B H=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro z hz
    apply Finset.sum_eq_zero
    intro y hy
    have zW := bonusW hz
    have yW := hW hy
    have many : 2 ≤ (attachments G f y).card := (Finset.mem_filter.mp hy).2
    have closed := C13CliqueEightBonusLedger.no_marked_contact M long clique avoid
      (outW z zW) (outW y yW) (off z zW) (off y yW) hz many
    exact ite_eq_right closed
  have cutEq := cut_union_left G B T H sep
  rw [splitL,noEdges,Nat.zero_add] at cutEq
  rw [cutEq] at remTally
  have tL : T⊆L := Finset.sdiff_subset
  have tSize : T.card=W.card-H.card-B.card := by
    have stock := Finset.card_union_of_disjoint sep
    rw [splitL,lSize] at stock
    omega
  have cleanH (z : Fin n) (hz : z∈H) := outW z (hW hz)
  have cleanT (z : Fin n) (hz : z∈T) := outW z (lW (tL hz))
  have marked (z : Fin n) (hz : z∈H) : 2 ≤ (attachments G f z).card :=
    (Finset.mem_filter.mp hz).2
  have markedEdges := C13CliqueEightMarkedRemainder.paid G f H cleanH marked clique avoid
  have markedCut := C13CliqueEightMarkedCut.cap G f T H (hL.symm.mono tL le_rfl) cleanT cleanH marked clique avoid
  have lightEdges := C13CliqueEightRemainder.paid G L (by omega) avoid
  have allEdges := C13CliqueEightRemainder.paid G W (by omega) avoid
  change G.edgeCountIn L.toList ≤ cap L.card at lightEdges
  change G.edgeCountIn W.toList ≤ cap W.card at allEdges
  have fine : G.edgeCountIn W.toList ≤ cap L.card+2*H.card+2*T.card+H.card := by omega
  rw [lSize,tSize] at fine
  have minEdge := le_min allEdges fine
  have reflection := finite_gap ⟨n,by omega⟩ lo ⟨W.card,by omega⟩
    (by change W.card+12 ≤ n-8;omega) ⟨H.card,by omega⟩ hSize ⟨B.card,by omega⟩
    (by change B.card ≤ W.card-H.card;omega) ⟨ends M,by omega⟩
  change 41+(n-8)+2*W.card+
    min (cap W.card) (cap (W.card-H.card)+2*H.card+2*(W.card-H.card-B.card)+H.card)+
    bound (H.card+ends M)+B.card+2 < C13OddRimBudget.manuscriptFloor n+2*ends M at reflection
  omega

#print axioms excludes
end Erdos556External.C13CliqueEightLongBudget
