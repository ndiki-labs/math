module
import all C13CliqueNineShortBudget
import all C13CliqueNineLongRows
import all C13CliqueNineMarkedCut
import all C13CliqueNineRemainder

/-! Christian Hissibini, private. The exterior cut and remaining
graph cannot pay the full density of a nine-clique and its shortest
long return. -/
namespace Erdos556External.C13CliqueNineLongBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueNineShortBudget C13CliqueNineLongRows C13CliqueTenRowLedger
open C13CliqueNineAttachmentCharge (bound paid)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev cap := C13CliqueNineRemainder.cap

private theorem finite_gap : ∀ b : Fin 50,38≤b.val →
    ∀ u : Fin 29, u.val+12≤b.val-9 → ∀ h : Fin 29,h.val≤u.val →
      44+(b.val-9)+2*u.val+
        min (cap u.val) (cap (u.val-h.val)+h.val+2*(u.val-h.val)+h.val)+bound (h.val+2)
      < C13OddRimBudget.manuscriptFloor b.val := by decide +kernel

private theorem edge_split {n : Nat} (G : Graph n) (A B : Finset (Fin n)) (apart : Disjoint A B) :
    G.edgeCountIn (A∪B).toList=
      G.edgeCountIn A.toList+G.edgeCountIn B.toList+directed G A B := by
  have sum := diagonal G (A∪B)
  rw [cut_union_left G A B (A∪B) apart,
    symmetric G A (A∪B),symmetric G B (A∪B),
    cut_union_left G A B A apart,cut_union_left G A B B apart,
    diagonal G A,diagonal G B,symmetric G B A] at sum
  omega

private theorem mono : Monotone bound := by
  intro x y xy
  unfold bound
  exact min_le_min (Nat.mul_le_mul_left _ xy) (max_le_max
    (Nat.mul_le_mul_left _ xy) (Nat.add_le_add_right (Nat.mul_le_mul_left _ xy) _))

theorem excludes {n : Nat} (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (f : Fin 9 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noTen : ¬∃ g : Fin 10 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 3) : False := by
  classical
  let K := cliqueSet f
  let R := Kᶜ
  let P := pathSet M
  let W := R \ P
  let label (z : Fin n) := (attachments G f z).card
  let H := W.filter (fun z=>2≤label z)
  let L := W \ H
  have long := C13CliqueNineLongGeometry.length G f clique avoid M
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
  have kSize : K.card=9 := by simp [K,cliqueSet]
  have rSize : R.card+9=n := by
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
  have tally := edge_split G K R kR
  rw [whole] at tally
  have full : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    apply G.edgeCountIn_perm
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr (by simp)
  rw [full,symmetric G K R] at tally
  have outTally := edge_split G P W pW
  rw [extPartition,symmetric G P W] at outTally
  have remTally := edge_split G H L hL
  rw [offPartition,symmetric G H L] at remTally
  have inside : G.edgeCountIn K.toList≤36 := by
    have edges := edges_cap G K
    rw [kSize] at edges
    exact edges.trans (by decide +kernel)
  have pathEdges := path_edges M long (by omega)
  change G.edgeCountIn P.toList≤M.length+3 at pathEdges
  have pathFirst := attached_on_path M
  change (P.filter (fun z=>0<label z)).card≤6 at pathFirst
  have pathMarked : (P.filter (fun z=>2≤label z)).card≤2 := by
    have sub : P.filter (fun z=>2≤label z)⊆({M.route.x,M.route.y} : Finset (Fin n)) := by
      intro x xIn
      obtain ⟨inP,multi⟩ := Finset.mem_filter.mp xIn
      obtain ⟨i,rfl⟩ := (in_path M x).mp inP
      by_cases first : i.val=0
      · have eq : i=0 := Fin.ext first
        simp only [eq,Finset.mem_insert,Finset.mem_singleton]
        exact Or.inl M.route.path.first
      by_cases last : i.val=M.length
      · have eq : i=Fin.last M.length := Fin.ext last
        simp [eq,M.route.path.last]
      have room := i.isLt
      exact (C13CliqueNineLongGeometry.no_internal_multiple M long i (by omega) (by omega) multi).elim
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have filterCard (t : Nat) : (R.filter (fun z=>t≤label z)).card=
      (P.filter (fun z=>t≤label z)).card+(W.filter (fun z=>t≤label z)).card := by
    rw [←extPartition,Finset.filter_union]
    exact Finset.card_union_of_disjoint (pW.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have markedTotal := filterCard 2
  change (R.filter (fun z=>2≤label z)).card=(P.filter _).card+H.card at markedTotal
  have firstTotal := filterCard 1
  simp only [Nat.one_le_iff_ne_zero] at firstTotal
  have firstCap : (R.filter (fun z=>0<label z)).card=
      (P.filter (fun z=>0<label z)).card+(W.filter (fun z=>0<label z)).card := by
    simpa only [Nat.pos_iff_ne_zero] using firstTotal
  have bill := attachment_count G f R outside clique noTen avoid
  change directed G R K≤(R.filter (fun z=>0<label z)).card+
    bound (R.filter (fun z=>2≤label z)).card at bill
  have surplus := mono (show (R.filter (fun z=>2≤label z)).card≤H.card+2 by omega)
  have point (z : Fin n) (hz : z∈W) := off_charge M long (outside z (wR hz))
    (fun hit=>(Finset.mem_sdiff.mp hz).2 ((in_path M z).mpr hit))
  have cut := Finset.sum_le_sum (s:=W) point
  change (∑ z∈W,((row G P z).card+(if 0<label z then 1 else 0)))≤∑ _z∈W,3 at cut
  rw [Finset.sum_add_distrib,←directed_rows,←Finset.sum_filter,Finset.sum_const,
      Finset.sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one] at cut
  have cleanH (z : Fin n) (hz : z∈H) := outside z (wR (hW hz))
  have cleanL (z : Fin n) (hz : z∈L) := outside z (wR (lW hz))
  have marked (z : Fin n) (hz : z∈H) : 2≤(attachments G f z).card :=
    (Finset.mem_filter.mp hz).2
  have three : ¬Nonempty (Route G f 3) := fun ⟨w⟩=>by
    have q := M.minimal 3 (by decide) w
    omega
  have markedEdges := C13NoFourPathBudget.edge_cap G H
    (C13CliqueThreeEdgeBudget.marked_noFour G f H cleanH marked three)
  have markedCut := C13CliqueNineMarkedCut.cap G f L H hL.symm cleanL cleanH marked clique avoid
  have lightEdges := C13CliqueNineRemainder.paid G L (by omega) avoid
  have allEdges := C13CliqueNineRemainder.paid G W (by omega) avoid
  change G.edgeCountIn L.toList≤cap L.card at lightEdges
  change G.edgeCountIn W.toList≤cap W.card at allEdges
  have fine : G.edgeCountIn W.toList≤cap L.card+H.card+2*L.card+H.card := by omega
  have minEdge := le_min allEdges fine
  rw [lSize] at minEdge
  have reflection := finite_gap ⟨n,by omega⟩ lo ⟨W.card,by omega⟩
    (by change W.card+12≤n-9;omega) ⟨H.card,by omega⟩ hSize
  change 44+(n-9)+2*W.card+
    min (cap W.card) (cap (W.card-H.card)+H.card+2*(W.card-H.card)+H.card)+bound (H.card+2)
    < C13OddRimBudget.manuscriptFloor n at reflection
  have estimate : G.edgeCount≤44+(n-9)+2*W.card+
    min (cap W.card) (cap (W.card-H.card)+H.card+2*(W.card-H.card)+H.card)+bound (H.card+2) := by
    omega
  exact (not_lt_of_ge (dense.trans estimate)) reflection

#print axioms excludes
end Erdos556External.C13CliqueNineLongBudget
