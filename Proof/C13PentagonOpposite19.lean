module
public meta import Lean.PrivateName
import all C13GirthNineSpanningCandidate

/-! Christian Hissibini, private. Prescribed odd paths in an actual bipartite cut with nineteen missing edges and two endpoints of degree at least five. -/
namespace Erdos556External.C13PentagonOpposite19

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false

macro "pentagonRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem erase_cost {V : Type} [DecidableEq V] (S : Finset V) (x : V) :
    S.card≤(S.erase x).card+1 := by
  by_cases has : x∈S
  · rw [Finset.card_erase_of_mem has]
    omega
  rw [Finset.erase_eq_of_notMem has]
  omega

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,G.Adj i j→part i≠part j)
    (leftSize : 17≤(side part c).card) (rightSize : 17≤(side part (!c)).card)
    (deficit : (side part c).card*(side part (!c)).card≤G.edgeCount+19)
    (x y : Fin n) (xSide : x∈side part c) (ySide : y∈side part (!c))
    (degX : 5≤G.degreeIn (sideList part (!c)) x) (degY : 5≤G.degreeIn (sideList part c) y) :
    ∀ l : Nat,7≤l → l≤11 → l%2=1 → Nonempty (G.SimplePath l x y) := by
  classical
  let hxDegree := G.degreeIn (sideList part (!c)) x
  let k := min 4 (hxDegree-2)
  have enough : 5≤hxDegree := degX
  have kCap : k≤4 := min_le_left _ _
  have kFit : k+2≤hxDegree := by
    have h := min_le_right 4 (hxDegree-2)
    change k≤hxDegree-2 at h
    omega
  let good := (side part c).filter (fun u=>(defects G part c u).card≤k)
  let bad := (side part c).filter (fun u=>k<(defects G part c u).card)
  have spend (u : Fin n) (hu : u∈bad) : k+1≤(defects G part c u).card := (Finset.mem_filter.mp hu).2
  have known := Finset.sum_le_sum (s:=bad) spend
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at known
  have all := oriented G part proper c
  have portion := Finset.sum_le_sum_of_subset (s:=bad) (f:=fun u=>(defects G part c u).card)
    (Finset.filter_subset _ _)
  have balance : bad.card*(k+1)≤19 := by omega
  have three_or_four : k=3 ∨ k=4 := by
    change min 4 (hxDegree-2)=3 ∨ min 4 (hxDegree-2)=4
    omega
  have small : (bad.erase x).card≤3 := by
    rcases three_or_four with kthree|kfour
    · rw [kthree] at balance
      have xDegree : hxDegree=5 := by
        change min 4 (hxDegree-2)=3 at kthree
        omega
      have eq := (pentagonRow% Erdos556External.C13BipartiteDefects.row_total) G part c x
      change hxDegree+_= _ at eq
      have alsoBad : x∈bad := Finset.mem_filter.mpr ⟨xSide,by omega⟩
      rw [Finset.card_erase_of_mem alsoBad]
      omega
    rw [kfour] at balance
    have le := Finset.card_erase_le (s:=bad) (a:=x)
    omega
  have wholeBad : bad.card≤4 := by
    rcases three_or_four with same | same <;> rw [same] at balance <;> omega
  have complete : good∪bad=side part c := by
    ext u
    by_cases h : (defects G part c u).card≤k
    · simp [good,bad,h,Nat.not_lt_of_ge h]
    simp [good,bad,h,Nat.lt_of_not_ge h]
  have goodLarge : 13≤good.card := by
    have cap := Finset.card_union_le good bad
    rw [complete] at cap
    omega
  let eligible := (neighbors G part (!c) y).erase x
  have eligibleCount : 4≤eligible.card := by
    have after := erase_cost (neighbors G part (!c) y) x
    rw [neighbors_card,Bool.not_not] at after
    change _≤eligible.card+1 at after
    omega
  have chosen : (eligible \ bad.erase x).Nonempty := by
    apply Finset.card_pos.mp
    have count := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left :
      eligible∩(bad.erase x)⊆eligible)
    have cap := Finset.card_le_card (Finset.inter_subset_right : eligible∩(bad.erase x)⊆bad.erase x)
    have reform : eligible \ (eligible∩bad.erase x)=eligible \ bad.erase x := by
      ext u
      simp [and_assoc]
    rw [reform] at count
    omega
  obtain ⟨last,lastIn⟩ := chosen
  obtain ⟨eligibleLast,notBad⟩ := Finset.mem_sdiff.mp lastIn
  obtain ⟨lastApart,hits⟩ := Finset.mem_erase.mp eligibleLast
  obtain ⟨sideLast,edgeLast⟩ := neighbors_spec.mp hits
  have inLeft : last∈side part c := by simpa only [Bool.not_not] using sideLast
  have lastDefects : (defects G part c last).card≤k :=
    Nat.le_of_not_gt (fun gt=>notBad (Finset.mem_erase.mpr ⟨lastApart,Finset.mem_filter.mpr ⟨inLeft,gt⟩⟩))
  let reserve := (good.erase x).erase last
  have ample : 11≤reserve.card := by
    have a := erase_cost good x
    have b := erase_cost (good.erase x) last
    change _≤reserve.card+1 at b
    omega
  have mem (u : Fin n) (hu : u∈reserve) : u∈side part c ∧ (defects G part c u).card≤k :=
    Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
  have clean (u : Fin n) (hu : u∈reserve) : u≠x ∧ u≠last :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1,(Finset.mem_erase.mp hu).1⟩
  intro l lower upper parity
  let j := (l-3)/2
  have length : 2*(j+1)+1=l := by dsimp [j];omega
  have jCap : j≤4 := by dsimp [j];omega
  rw [←length]
  apply C13FreshCommonNeighbours.from_shore_pool G part c j x last y xSide inLeft ySide
    lastApart.symm (G.symmetric edgeLast) reserve (by omega) (fun u hu=>(mem u hu).1) clean
  · have eq := (pentagonRow% Erdos556External.C13BipartiteDefects.row_total) G part c last
    omega
  · intro u hu
    have eq := (pentagonRow% Erdos556External.C13BipartiteDefects.row_total) G part c u
    have loss := (mem u hu).2
    omega
  · intro u hu
    have eq := (pentagonRow% Erdos556External.C13BipartiteDefects.row_total) G part c u
    have endEq := (pentagonRow% Erdos556External.C13BipartiteDefects.row_total) G part c last
    have loss := (mem u hu).2
    omega
  intro u hu v hv
  have first := (pentagonRow% Erdos556External.C13BipartiteDefects.row_total) G part c u
  have second := (pentagonRow% Erdos556External.C13BipartiteDefects.row_total) G part c v
  have uLoss := (mem u hu).2
  have vLoss := (mem v hv).2
  omega

set_option pp.fullNames true in
#check @paths
#print axioms paths

end Erdos556External.C13PentagonOpposite19
