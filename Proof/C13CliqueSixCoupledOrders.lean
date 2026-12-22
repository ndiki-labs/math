module
public meta import Lean.PrivateName
import all C13CliqueSixCoreBudget
import all C13ColourSixShortenedFrontier

/-! Christian Hissibini, private. Couple the cut charge to the light
component's own edges, and exclude block order 46 and return length 14. -/
namespace Erdos556External.C13CliqueSixCoupledOrders

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueNineShortBudget C13CliqueSixLongRows C13CliqueSixLongBudget
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "coupledSixSplit%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))
macro "sixRowBill%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueSixLongBudget
    `Erdos556External.C13CliqueSixLongBudget.bill_attach))

variable {n : Nat} {G : Graph n} {f : Fin 6 ↪ Fin n}

private def empty (u h : Nat) : Nat :=
  cap (u-h)+min (h*(u-h)) (C13CliqueSixActiveCut.emptyCap u)

private def complete (u h t : Nat) : Nat :=
  C13CliqueSixCoreLight.lightCap (u-h) t +
    min (h*(u-h)) (max (2*u+t-6) (if 4≤h then 2*u+(u-h)-8 else 0))

private theorem table : ∀ n : Fin 50,46≤n.val → ∀ p : Fin 15,11≤p.val →
    let u := n.val-7-p.val
    ∀ h : Fin 32,h.val≤u → ∀ j : Fin 3,∀ t : Fin 32,
      (t.val=0 ∨ (3≤t.val ∧ t.val≤u-h.val ∧ 3≤h.val)) →
      C13OddRimBudget.manuscriptFloor n.val ≤ base n.val u h.val j.val+
        min (cap u) (5*h.val/2+(if t.val=0 then empty u h.val else complete u h.val t.val)) →
      47≤n.val ∧ p.val≤13 := by decide +kernel

private theorem close_profiles (M : Shortest G f 6) (long : 11≤M.length)
    (lo : 46≤n) (hi : n≤49) (brief : M.length≤14) (W : Finset (Fin n)) (room : W.card≤31)
    (avoid : ¬G.ContainsCycle 13)
    (out : ∀ x∈W,x∉Set.range f) (markedRoom : (marked G f W).card≤W.card)
    (floor : C13OddRimBudget.manuscriptFloor n≤base n W.card (marked G f W).card (ends M)+G.edgeCountIn W.toList)
    (size : W.card=n-7-M.length) : 47≤n ∧ M.length≤13 := by
  classical
  let H := marked G f W
  let L := W\H
  let j := ends M
  have hW : H⊆W := Finset.filter_subset _ _
  have lW : L⊆W := Finset.sdiff_subset
  have lRoom := (Finset.card_le_card lW).trans room
  have rel : L.card=W.card-H.card := Finset.card_sdiff_of_subset hW
  have width : H.card+L.card=W.card := by
    have h : H.card≤W.card := markedRoom
    omega
  have apart : Disjoint H L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hW
  have free : C13CliqueSevenBipartiteCore.Free G H L := by
    intro x hx y hy
    rw [cover]
    exact no_six M long out hx hy
  have dH : C13CliqueSixMarkedEdges.Free G H := by
    intro x y
    rintro ⟨P⟩
    exact free x (head_mem P) y (tail_mem P) ⟨⟨P.path,fun i=>Finset.mem_union_left L (P.contained i)⟩⟩
  have pay := C13CliqueSixMarkedEdges.paid G H dH
  have paidH : G.edgeCountIn H.toList≤5*H.card/2 := by omega
  have bill := (coupledSixSplit%) G H L apart
  rw [cover] at bill
  have baseCut : directed G H L≤H.card*L.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H) (fun x (_ : x∈H)=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  obtain ⟨t,h⟩ := C13CliqueSixCoreBudget.sharpen G H L apart free lRoom avoid
  have ⟨valid,debt⟩ :
      (t=0 ∨ (3≤t ∧ t≤W.card-H.card ∧ 3≤H.card)) ∧
      G.edgeCountIn W.toList≤5*H.card/2+
        (if t=0 then empty W.card H.card else complete W.card H.card t) := by
    rcases h with ⟨rfl,limit,cut⟩|⟨tLow,tHigh,hLow,light,cut⟩
    · refine ⟨Or.inl rfl,?_⟩
      rw [if_pos rfl]
      unfold empty
      rw [←rel]
      have minCut := le_min baseCut cut
      rw [width] at minCut
      omega
    refine ⟨Or.inr ⟨tLow,rel ▸ tHigh,hLow⟩,?_⟩
    rw [if_neg (by omega : t≠0)]
    unfold complete
    rw [←rel]
    have cutBig : directed G H L≤max (2*W.card+t-6) (if 4≤H.card then 2*W.card+L.card-8 else 0) := by
      rcases cut with h|⟨hSize,h⟩
      · rw [width] at h
        exact h.trans (le_max_left _ _)
      rw [width] at h
      rw [if_pos hSize]
      exact h.trans (le_max_right _ _)
    have cap := le_min baseCut cutBig
    omega
  have other : G.edgeCountIn W.toList≤cap W.card := C13CliqueSixRemainder.paid G W room avoid
  have checks := le_min other debt
  change C13OddRimBudget.manuscriptFloor n≤base n W.card H.card j+G.edgeCountIn W.toList at floor
  have ht : t<32 := by rcases valid with rfl|⟨_,bound,_⟩ <;> omega
  have jSize : j<3 := Nat.lt_succ_of_le (C13CliqueSixPathContacts.end_count M)
  have suitable :
      C13OddRimBudget.manuscriptFloor n≤base n W.card H.card j+
        min (cap W.card) (5*H.card/2+(if t=0 then empty W.card H.card else complete W.card H.card t)) := by
    omega
  have floor' : C13OddRimBudget.manuscriptFloor n≤base n (n-7-M.length) H.card j+
        min (cap (n-7-M.length))
          (5*H.card/2+(if t=0 then empty (n-7-M.length) H.card else complete (n-7-M.length) H.card t)) :=
    congrArg (fun u=>base n u H.card j+
      min (cap u) (5*H.card/2+(if t=0 then empty u H.card else complete u H.card t))) size ▸ suitable
  have valid' : t=0 ∨ (3≤t ∧ t≤n-7-M.length-H.card ∧ 3≤H.card) := by
    exact congrArg (fun u=>t=0 ∨ (3≤t ∧ t≤u-H.card ∧ 3≤H.card)) size ▸ valid
  exact table ⟨n,by omega⟩ lo ⟨M.length,by omega⟩ long ⟨H.card,by omega⟩
    (show H.card≤n-7-M.length by omega) ⟨j,jSize⟩ ⟨t,ht⟩ valid' floor'
theorem refine_orders (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13) (f : Fin 6 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (noSeven : ¬∃ g : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true)
    (M : Shortest G f 6) (atLeast : 46≤n) (brief : M.length≤14) :
    47≤n ∧ M.length≤13 := by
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
  have attachP := (sixRowBill%) P (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (rOut x (pR hx)))
  have attachW := (sixRowBill%) W (fun x hx=>C13CliqueSixShortBudget.att_cap G f clique noSeven (out x hx))
  change (∑ x∈W,(attachments G f x).card)≤
    (W.filter (fun x=>0<(attachments G f x).card)).card+4*H.card at attachW
  have contact := C13CliqueSixOffContacts.paid M long W out off
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at contact
  have small := edges_cap G K
  rw [kSize] at small
  have kEdges : G.edgeCountIn K.toList≤15 := small.trans (by decide +kernel)
  have kR : Disjoint K R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_compl.mp y) x)
  have full := (coupledSixSplit%) G K R kR
  rw [show K∪R=Finset.univ from Finset.union_compl _,symmetric G K R] at full
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have sumR : (∑ x∈R,(attachments G f x).card) =
      (∑ x∈P,(attachments G f x).card)+(∑ x∈W,(attachments G f x).card) := by rw [←cover,Finset.sum_union apart]
  rw [all,clique_cut G f R,sumR] at full
  have external := (coupledSixSplit%) G P W apart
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
  have adjust : W.card=n-7-M.length := by omega
  have paid := close_profiles M long atLeast hi brief W room avoid out hRoom
    (show C13OddRimBudget.manuscriptFloor n≤base n W.card H.card j+G.edgeCountIn W.toList by omega)
    (show W.card=n-7-M.length by exact adjust)
  exact paid


#print axioms refine_orders
end Erdos556External.C13CliqueSixCoupledOrders
