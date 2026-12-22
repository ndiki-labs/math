module
import all C13CliqueTenLongPayments
import all C13CliqueSmallExterior
import all C13OddRimBudget

/-! Christian Hissibini, private. In the actual dense block, a
ten-clique cannot have an exterior return of length at least two
between distinct anchors. -/
namespace Erdos556External.C13CliqueTenLongBudget

open RamseyC12 C13CliqueRestrictedEar C13CliqueTenLongGeometry
open C13CliqueTenLongPartition C13CliqueTenLongPayments C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem floor_gap : ∀ b : Fin 50,38≤b.val →
    12*(b.val-10)<79+C13OddRimBudget.manuscriptFloor b.val := by decide +kernel

private theorem payment (r p j x s l e : Nat) (rMin : 28≤r) (pMin : 11≤p)
    (lengths : p+1+l≤r) (marked : j≤2) (path : s+j=p+1) (stock : x+s+l=r)
    (charge : e+(if j=2 then l else 0)≤45+2*(r-(p-3))+8*x+3*l+s+7*(l-1)) :
    79+e≤12*r := by
  by_cases both : j=2
  · rw [ite_eq_left both] at charge
    by_cases empty : l=0 <;> omega
  rw [ite_eq_right both] at charge
  by_cases empty : l=0 <;> omega

theorem excludes {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (noEleven : ForbidsEleven G)
    (lo : 38≤n) (hi : n≤49)
    (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount) (avoid : ¬G.ContainsCycle 13)
    (present : ∃ k,2≤k ∧ Nonempty (Route G f k)) : False := by
  classical
  obtain ⟨M⟩ := recruit G f present
  have long : 11≤M.length := length G f clique avoid M
  let K := cliqueSet f
  let R := exteriorSet f
  let V := onPath M
  let X := marked G f
  let P := retained M
  let W := other M
  let S := middleSet M
  let j := (V∩X).card
  obtain ⟨kx,kp,kw,xp,xw,pw,all,outer⟩ := partition M
  have geometry := quad G K X P W kx kp kw xp xw pw all
  have stock : X.card+P.card+W.card=R.card := by
    have h := congrArg Finset.card outer
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xw,pw⟩),
      Finset.card_union_of_disjoint xp] at h
  have rSize : R.card=n-10 := size_exterior
  have sSize : S.card=M.length-3 := size_protected M long
  have vSize : V.card=M.length+1 := size_path M
  have ends : j≤2 ∧ (j=2→Multiple G f M.route.x ∧ Multiple G f M.route.y) := endpoint_count M long
  have pSize : P.card+j=M.length+1 :=
    (Finset.card_sdiff_add_card_inter V X).trans vSize
  have vw : Disjoint V W := Finset.disjoint_left.mpr (fun _ hv hw=>
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hv))
  have together : V∪W⊆R := Finset.union_subset (onPath_exterior M) Finset.sdiff_subset
  have room := Finset.card_le_card together
  rw [Finset.card_union_of_disjoint vw,vSize] at room
  have wSize : W.card≤27 := by omega
  have countK := edge_of_small_part G K (by change (cliqueSet f).card≤10;rw [size_clique])
  have countP : G.edgeCountIn P.toList≤P.card := edges_on_path M
  obtain ⟨u,once,edgeEq⟩ := G.induced_from_list W.toList W.nodup_toList
  let H := G.induced u once
  have clean : ¬H.ContainsCycle 13 := by
    rintro ⟨v,vOnce,connected⟩
    exact avoid ⟨u∘v,once.comp vOnce,connected⟩
  have countW : G.edgeCountIn W.toList≤7*(W.card-1) := by
    rw [←edgeEq,←Finset.length_toList]
    exact C13CliqueSmallExterior.linear_sharp H (by rw [Finset.length_toList];exact wSize) clean
  have first := multiple_charge M long clique avoid
  change G.edgeCountIn X.toList+directed G P X+directed G W X≤R.card-S.card at first
  have second := shared_charge M long clique noEleven j ends.2
  change directed G R K+directed G W P+(if j=2 then W.card else 0)≤
    R.card-S.card+8*X.card+3*W.card at second
  have kCharge : directed G R K=directed G X K+directed G P K+directed G W K := by
    calc
      directed G R K=directed G ((X∪P)∪W) K := congrArg (fun D=>directed G D K) outer.symm
      _ = _ := by rw [cut_union_left G _ _ _ (Finset.disjoint_union_left.mpr ⟨xw,pw⟩),
        cut_union_left G _ _ _ xp]
  rw [kCharge] at second
  have total : G.edgeCount+(if j=2 then W.card else 0)≤
      45+2*(R.card-(M.length-3))+8*X.card+3*W.card+P.card+7*(W.card-1) := by
    rw [sSize] at first second
    omega
  have bound := payment R.card M.length j X.card P.card W.card G.edgeCount
    (by omega) long room ends.1 pSize stock total
  have gap := floor_gap ⟨n,by omega⟩ lo
  change 12*(n-10)<79+C13OddRimBudget.manuscriptFloor n at gap
  omega

#print axioms excludes
end Erdos556External.C13CliqueTenLongBudget
