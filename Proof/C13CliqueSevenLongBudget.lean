module
public meta import Lean.PrivateName
import all C13CliqueSevenHardBipartite
import all C13CliqueSevenLongContacts
import all C13CliqueSevenHighSparsity

/-! Christian Hissibini, private. Exclude the remaining long return at
a seven-clique in the physical dense block whose order is 38 through 49. -/
namespace Erdos556External.C13CliqueSevenLongBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13CliqueSevenLongRows C13CliqueSevenLongInside C13CliqueSevenNearLedger
open C13CliqueSevenHighAnchors C13CliqueNineShortBudget C13CliqueTenRowLedger
open C13CliqueSevenLongNumbers
open C13CliqueSevenPathContacts (ends)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "splitSevenLong%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

private theorem anchor_cost (S : Finset (Fin n))
    (upper : ∀ x∈S,(attachments G f x).card≤6) :
    (∑ x∈S,(attachments G f x).card) ≤
      (S.filter (fun x=>0<(attachments G f x).card)).card +
      4*(marked G f S).card+(highSet G f S).card := by
  classical
  have point (x : Fin n) (hx : x∈S) :
      (attachments G f x).card ≤ (if 0<(attachments G f x).card then 1 else 0) +
      (if 2≤(attachments G f x).card then 4 else 0) +
      (if (attachments G f x).card=6 then 1 else 0) := by
    have cap := upper x hx
    split <;> split <;> split <;> omega
  have sum := Finset.sum_le_sum (s:=S) point
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_one] at sum
  rw [Nat.mul_comm _ 4] at sum
  exact sum

private theorem high_exterior (W R : Finset (Fin n)) (within : W⊆R)
    (out : ∀ z∈R,z∉Set.range f) (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (avoid : ¬G.ContainsCycle 13) (active : 6≤(highSet G f R).card) (room : W.card≤30) :
    G.edgeCountIn W.toList≤W.card-(highSet G f W).card+cap (W.card-(highSet G f W).card) := by
  classical
  let B := highSet G f W
  let D := W\B
  have sub : B⊆W := Finset.filter_subset _ _
  have highR (x : Fin n) (hx : x∈B) : x∈highSet G f R :=
    Finset.mem_filter.mpr ⟨within (sub hx),(Finset.mem_filter.mp hx).2⟩
  have share : B∪D=W := Finset.union_sdiff_of_subset sub
  have apart : Disjoint B D := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have dSize : D.card=W.card-B.card := Finset.card_sdiff_of_subset sub
  have stable : directed G B B=0 := by
    unfold directed
    exact Finset.sum_eq_zero (fun x hx=>Finset.sum_eq_zero (fun y hy=>ite_eq_right
      (C13CliqueSevenHighSparsity.stable G f R out clique avoid active (highR x hx) (highR y hy))))
  rw [diagonal] at stable
  have every (z : Fin n) (hz : z∈D) : (row G B z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xB,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yB,zy⟩ := Finset.mem_filter.mp hy
    obtain ⟨zW,zLow⟩ := Finset.mem_sdiff.mp hz
    have low : z∉highSet G f R := fun eq=>zLow (Finset.mem_filter.mpr ⟨zW,(Finset.mem_filter.mp eq).2⟩)
    exact C13CliqueSevenHighSparsity.neighbor G f R out clique avoid active (highR x xB) (highR y yB)
      (within zW) low ((G.symm _ _).trans zx) zy
  have cross := Finset.sum_le_sum (s:=D) every
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cross
  have exchange := (splitSevenLong%) G B D apart
  rw [share,symmetric G B D] at exchange
  have remain := C13CliqueSevenRemainder.paid G D
    ((Finset.card_le_card (Finset.sdiff_subset : D⊆W)).trans room) avoid
  change G.edgeCountIn D.toList≤cap D.card at remain
  change G.edgeCountIn W.toList≤W.card-B.card+cap (W.card-B.card)
  rw [←dSize]
  omega

theorem excludes (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (avoid : ¬G.ContainsCycle 13) (f : Fin 7 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noEight : ¬∃ g : Fin 8 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (longRoute : ∃ k,5≤k ∧ Nonempty (Route G f k)) : False := by
  classical
  obtain ⟨M⟩ := recruit G f longRoute
  have long := C13CliqueSevenLongGeometry.length G f clique avoid M
  let K := cliqueSet f
  let R := Kᶜ
  let P := pathSet M
  let W := R\P
  let H := marked G f W
  let Z := nearSet M W
  let B := highSet G f R
  let J := highSet G f W
  have rOut (x : Fin n) (hx : x∈R) : x∉Set.range f := by simpa [R,K,in_clique] using hx
  have pR : P⊆R := by
    intro x hx
    apply Finset.mem_compl.mpr
    rintro inK
    obtain ⟨i,rfl⟩ := (in_path M x).mp hx
    exact M.route.exterior i ((in_clique f _).mp inK)
  have wR : W⊆R := Finset.sdiff_subset
  have out (x : Fin n) (hx : x∈W) : x∉Set.range f := rOut x (wR hx)
  have off (x : Fin n) (hx : x∈W) : x∉Set.range M.route.path.vertex :=
    fun hit=>(Finset.mem_sdiff.mp hx).2 ((in_path M x).mpr hit)
  have kSize : K.card=7 := by simp [K,cliqueSet]
  have rSize : R.card=n-7 := by simp [R,Finset.card_compl,kSize]
  have pSize : P.card=M.length+1 := by simp [P,pathSet]
  have apart : Disjoint P W := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have covered : P∪W=R := Finset.union_sdiff_of_subset pR
  have wSize : P.card+W.card=R.card := by
    rw [←Finset.card_union_of_disjoint apart,covered]
  have outsideSize : W.card<n-18 := by omega
  have room : W.card≤30 := by omega
  have hW : H⊆W := Finset.filter_subset _ _
  have hCount := Finset.card_le_card hW
  have zCount : Z.card≤W.card-H.card := by
    have eq := Finset.card_union_of_disjoint (near_disjoint M long W out off)
    have sub : (H∪Z).card≤W.card := Finset.card_le_card (Finset.union_subset hW (near_subset M W))
    change (H∪Z).card=H.card+Z.card at eq
    omega
  have ends := C13CliqueSevenPathContacts.end_count M
  have empty := both_empty M long W out off
  have highP : (highSet G f P).card≤C13CliqueSevenPathContacts.ends M := by
    have sub : highSet G f P⊆marked G f P := by
      intro x hx
      obtain ⟨inP,six⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨inP,by omega⟩
    exact (Finset.card_le_card sub).trans (C13CliqueSevenPathContacts.marked_ends M long)
  have jBound : J.card≤H.card := Finset.card_le_card (by
    intro x hx
    obtain ⟨mem,six⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem,by omega⟩)
  have highBalance : (highSet G f P).card+J.card=B.card := by
    have decomp : highSet G f P∪J=B := by
      change P.filter _∪W.filter _ = R.filter _
      rw [←Finset.filter_union,covered]
    have d : Disjoint (highSet G f P) J := apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact (Finset.card_union_of_disjoint d).symm.trans (congrArg Finset.card decomp)
  have billP := anchor_cost P (fun x hx=>att_cap G f clique noEight (rOut x (pR hx)))
  have billW := anchor_cost W (fun x hx=>att_cap G f clique noEight (out x hx))
  have pMarked : (marked G f P).card≤C13CliqueSevenPathContacts.ends M :=
    C13CliqueSevenPathContacts.marked_ends M long
  have pLive := C13CliqueSevenPathContacts.paid M long
  have cW := C13CliqueSevenLongContacts.paid M long W out off
  have pathCost : G.edgeCountIn P.toList≤M.length+8 := C13CliqueSevenLongRows.path_edges M long
  have kCost := edges_cap G K
  rw [kSize] at kCost
  have kEdges : G.edgeCountIn K.toList≤21 := kCost.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (splitSevenLong%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by
    rw [←covered,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (splitSevenLong%) G P W apart
  rw [covered,symmetric G P W,directed_rows] at external
  change G.edgeCountIn R.toList=G.edgeCountIn P.toList+G.edgeCountIn W.toList+
    (∑ z∈W,(row G (pathSet M) z).card) at external
  simp_rw [C13CliqueSevenOffRows.row_count M] at external
  change (P.filter (fun x=>0<(attachments G f x).card)).card ≤
    (if C13CliqueSevenPathContacts.ends M=2 then 2 else 6) at pLive
  have totalEdge : G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn P.toList+
      G.edgeCountIn W.toList+(∑ x∈W,(C13CliqueSevenOffRows.slots M x).card)+
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by
    rw [external] at full
    simpa only [Nat.add_assoc] using full
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cW
  have tally : G.edgeCount≤base n W.card H.card (C13CliqueSevenPathContacts.ends M) Z.card+
      G.edgeCountIn W.toList+B.card := by
    change (∑ x∈W,(C13CliqueSevenOffRows.slots M x).card)+
       (W.filter (fun x=>0<(attachments G f x).card)).card ≤
       3*W.card+bonus (C13CliqueSevenPathContacts.ends M) Z.card at cW
    change (∑ x∈W,(attachments G f x).card)≤
      (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card+J.card at billW
    unfold base
    omega
  have paidInside := C13CliqueSevenLongInside.paid M long W out off room avoid
  change G.edgeCountIn W.toList≤ inside W.card H.card (C13CliqueSevenPathContacts.ends M) Z.card at paidInside
  by_cases large : 6≤B.card
  · have extra := high_exterior W R wR rOut clique avoid large room
    change G.edgeCountIn W.toList≤W.card-J.card+cap (W.card-J.card) at extra
    have enough : 6≤J.card+C13CliqueSevenPathContacts.ends M := by omega
    have arith := many lo hi outsideSize hCount ends zCount empty jBound enough
    have eCap := le_min paidInside extra
    omega
  have few : B.card≤min (H.card+C13CliqueSevenPathContacts.ends M) 5 := by omega
  rcases ordinary lo hi outsideSize hCount ends zCount empty with covered|⟨exactOrder,thirty,hSmall⟩
  · unfold critical at covered
    omega
  have tight : critical n W.card H.card (C13CliqueSevenPathContacts.ends M) Z.card := by
    unfold critical
    omega
  have exactTight : critical 49 30 H.card (C13CliqueSevenPathContacts.ends M) Z.card := by
    simpa only [exactOrder,thirty] using tight
  have resolved := C13CliqueSevenHardBipartite.paid M long W out off thirty hSmall avoid exactTight
  have sameBase : base n W.card H.card (C13CliqueSevenPathContacts.ends M) Z.card =
      base 49 30 H.card (C13CliqueSevenPathContacts.ends M) Z.card :=
    congrArg₂ (fun b u=>base b u H.card (C13CliqueSevenPathContacts.ends M) Z.card) exactOrder thirty
  rw [sameBase] at tally
  have newFloor : C13OddRimBudget.manuscriptFloor 49≤G.edgeCount :=
    (congrArg C13OddRimBudget.manuscriptFloor exactOrder) ▸ dense
  change base 49 30 H.card (C13CliqueSevenPathContacts.ends M) Z.card+G.edgeCountIn W.toList+
    min (H.card+C13CliqueSevenPathContacts.ends M) 5<C13OddRimBudget.manuscriptFloor 49 at resolved
  omega

#print axioms excludes
end Erdos556External.C13CliqueSevenLongBudget
