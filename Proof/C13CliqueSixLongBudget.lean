module
public meta import Lean.PrivateName
import all C13CliqueSixShortBudget
import all C13CliqueSixMarkedEdges
import all C13CliqueSixOffContacts
import all C13CliqueSixCut
import all C13CliqueSixRemainder

/-! Christian Hissibini, private. Bound the actual shortest long return
at a six-clique using charges for physical edges, not graph enumeration. -/
namespace Erdos556External.C13CliqueSixLongBudget

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueNineShortBudget C13CliqueSixLongRows
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "splitSixLong%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

noncomputable def marked (G : Graph n) (f : Fin 6 ↪ Fin n) (S : Finset (Fin n)) :=
  S.filter (fun x=>2≤(attachments G f x).card)

abbrev cap := C13CliqueSixRemainder.cap

theorem no_six (M : Shortest G f 6) (long : 11≤M.length) {W : Finset (Fin n)}
    (out : ∀ x∈W,x∉Set.range f) {x y : Fin n} (hx : x∈marked G f W)
    (hy : y∈marked G f W) :
    ¬Nonempty (On (relation G) 6 x y (↑W : Set (Fin n))) := by
  rintro ⟨P⟩
  have many := (Finset.mem_filter.mp hx).2
  have atY : 0<(attachments G f y).card := by have := (Finset.mem_filter.mp hy).2;omega
  obtain ⟨a,b,apart,first,last⟩ := distinct_labels many atY
  have tooShort := M.minimal 6 (by decide) ⟨x,y,a,b,apart,first,last,P.path,fun i=>out _ (P.contained i)⟩
  omega

def interiorCap (u h : Nat) : Nat :=
  min (cap u) (cap (u-h)+(5*h)/2+C13CliqueSixCut.cap h (u-h))

theorem exterior (M : Shortest G f 6) (long : 11≤M.length) (W : Finset (Fin n))
    (out : ∀ x∈W,x∉Set.range f) (room : W.card≤31) (avoid : ¬G.ContainsCycle 13) :
    G.edgeCountIn W.toList≤ interiorCap W.card (marked G f W).card := by
  classical
  let H := marked G f W
  let L := W\H
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 hx)
  have union : H∪L=W := Finset.union_sdiff_of_subset hW
  have lSize : L.card=W.card-H.card := Finset.card_sdiff_of_subset hW
  have free : C13CliqueSevenBipartiteCore.Free G H L := by
    intro x hx y hy
    rw [union]
    exact no_six M long out hx hy
  have cleanH : C13CliqueSixMarkedEdges.Free G H := by
    intro x y
    rintro ⟨P⟩
    exact free x (head_mem P) y (tail_mem P) ⟨⟨P.path,fun i=>Finset.mem_union_left L (P.contained i)⟩⟩
  have edgesH := C13CliqueSixMarkedEdges.paid G H cleanH
  have edgesL : G.edgeCountIn L.toList≤cap L.card :=
    C13CliqueSixRemainder.paid G L ((Finset.card_le_card lW).trans room) avoid
  have cut := C13CliqueSixCut.paid G H L apart free
  have bill := (splitSixLong%) G H L apart
  rw [union] at bill
  unfold interiorCap
  apply le_min (C13CliqueSixRemainder.paid G W room avoid)
  change G.edgeCountIn W.toList≤cap (W.card-H.card)+(5*H.card)/2+C13CliqueSixCut.cap H.card (W.card-H.card)
  rw [←lSize]
  omega

def base (b u h j : Nat) : Nat :=
  21+(b-6)+3*u+(if j=2 then 2 else if j=1 then 7 else 8)+4*(h+j)+C13CliqueSixOffContacts.bonus u j

private theorem remaining_profiles : ∀ b : Fin 50,38≤b.val → ∀ u : Fin 32,u.val<b.val-17 →
    ∀ h : Fin 32,h.val≤u.val → ∀ j : Fin 3,
      C13OddRimBudget.manuscriptFloor b.val≤base b.val u.val h.val j.val+interiorCap u.val h.val →
      46≤b.val ∧ b.val-6-u.val-1≤14 := by decide +kernel

private theorem bill_attach (S : Finset (Fin n)) (upper : ∀ x∈S,(attachments G f x).card≤5) :
    (∑ x∈S,(attachments G f x).card)≤
      (S.filter (fun x=>0<(attachments G f x).card)).card+4*(marked G f S).card := by
  classical
  have point (x : Fin n) (hx : x∈S) :
      (attachments G f x).card≤(if 0<(attachments G f x).card then 1 else 0)+
        (if 2≤(attachments G f x).card then 4 else 0) := by
    have limit := upper x hx
    split <;> split <;> omega
  have pay := Finset.sum_le_sum (s:=S) point
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at pay
  rw [Nat.mul_comm _ 4] at pay
  exact pay

theorem restrict (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) :
    46≤n ∧ 11≤M.length ∧ M.length≤14 := by
  classical
  have long := C13CliqueSixLongGeometry.length G f clique avoid M
  let K := cliqueSet f
  let R := Kᶜ
  let P := pathSet M
  let W := R\P
  let H := marked G f W
  let j := ends M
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
    fun touch=>(Finset.mem_sdiff.mp hx).2 ((in_path M x).mpr touch)
  have kSize : K.card=6 := by simp [K,cliqueSet]
  have rSize : R.card=n-6 := by simp [R,Finset.card_compl,kSize]
  have pSize : P.card=M.length+1 := by simp [P,pathSet]
  have apart : Disjoint P W := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : P∪W=R := Finset.union_sdiff_of_subset pR
  have wSize : P.card+W.card=R.card := by rw [←Finset.card_union_of_disjoint apart,cover]
  have uRoom : W.card<n-17 := by omega
  have room : W.card≤31 := by omega
  have hRoom : H.card≤W.card := Finset.card_le_card (Finset.filter_subset _ _)
  have jRoom : j≤2 := C13CliqueSixPathContacts.end_count M
  have pEdges : G.edgeCountIn P.toList≤M.length+7 := C13CliqueSixLongRows.path_edges M long
  have pMarked : (marked G f P).card≤j := C13CliqueSixPathContacts.marked_ends M long
  have pLive : (P.filter (fun x=>0<(attachments G f x).card)).card≤
      if j=2 then 2 else if j=1 then 7 else 8 :=
    C13CliqueSixPathContacts.paid M long
  have attachP := bill_attach P (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (rOut x (pR hx)))
  have attachW := bill_attach W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have contact := C13CliqueSixOffContacts.paid M long W out off
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at contact
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (splitSixLong%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (splitSixLong%) G P W apart
  rw [cover,symmetric G P W,directed_rows] at external
  change G.edgeCountIn R.toList=G.edgeCountIn P.toList+G.edgeCountIn W.toList+
    (∑ z∈W,(row G (pathSet M) z).card) at external
  simp_rw [C13CliqueSixOffRows.row_count M] at external
  change (∑ x∈W,(C13CliqueSixOffRows.slots M x).card)+
      (W.filter (fun x=>0<(attachments G f x).card)).card≤
       4*W.card+C13CliqueSixOffContacts.bonus W.card j at contact
  have totalEdge : G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn P.toList+
      G.edgeCountIn W.toList+(∑ x∈W,(C13CliqueSixOffRows.slots M x).card)+
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by
    rw [external] at full
    simpa only [Nat.add_assoc] using full
  have tally : G.edgeCount≤base n W.card H.card j+G.edgeCountIn W.toList := by
    unfold base
    omega
  have rest : G.edgeCountIn W.toList≤ interiorCap W.card H.card := exterior M long W out room avoid
  have floor : C13OddRimBudget.manuscriptFloor n≤base n W.card H.card j+interiorCap W.card H.card := by omega
  have bounds := remaining_profiles ⟨n,by omega⟩ lo ⟨W.card,by omega⟩ uRoom ⟨H.card,by omega⟩ hRoom
    ⟨j,by omega⟩ floor
  change 46≤n ∧ n-6-W.card-1≤14 at bounds
  exact ⟨bounds.1,long,by omega⟩

#print axioms restrict
end Erdos556External.C13CliqueSixLongBudget
