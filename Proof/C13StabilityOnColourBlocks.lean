module
import all C13StabilityRecruitment
import all C13StableClosesNineteen
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini, private. Match the stability reduction to the
colour block used by the true order-19 and order-39 consumers. -/
namespace Erdos556External.C13StabilityOnColourBlocks

open SimpleGraph
open C13StabilityRecruitment
open scoped BigOperators
set_option autoImplicit false

def actual {n : Nat} (G : RamseyC9.Graph n) : SimpleGraph (Fin n) where
  Adj := G.Adj
  symm := ⟨fun _ _ e=>G.symmetric e⟩
  loopless := ⟨G.loopless⟩

private theorem density {n : Nat} (G : RamseyC9.Graph n) : (actual G).edgeSet.ncard=G.edgeCount := by
  classical
  let H := actual G
  let L := List.finRange n
  have lSet : L.toFinset=(Finset.univ : Finset (Fin n)) := by ext i; simp [L]
  have degree (v : Fin n) : G.degreeIn L v=H.degree v := by
    let p : Fin n→Bool := fun w=>decide (G.Adj v w)
    have realSet : (L.filter p).toFinset=H.neighborFinset v := by
      ext w
      simp only [List.mem_toFinset,List.mem_filter,mem_neighborFinset,p,decide_eq_true_eq]
      exact ⟨fun h=>h.2,fun e=>⟨List.mem_finRange _,e⟩⟩
    have count := congrArg Finset.card realSet
    rw [List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p),
      H.card_neighborFinset_eq_degree,←List.countP_eq_length_filter] at count
    exact count
  have degrees := G.degree_sum L
  rw [G.edgeCountIn_finRange] at degrees
  have sum : (L.map (G.degreeIn L)).sum=(∑ v,H.degree v) := by
    rw [show G.degreeIn L=(fun v=>H.degree v) from funext degree]
    have count := Finset.sum_list_map_count L (fun v=>H.degree v)
    rw [lSet] at count
    rw [count]
    apply Finset.sum_congr rfl
    intro v _
    rw [List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange v)]
    simp
  have hand := H.sum_degrees_eq_twice_card_edges
  rw [sum,hand] at degrees
  have edges : H.edgeFinset.card=H.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
  change H.edgeSet.ncard=G.edgeCount
  rw [←edges]
  omega

private theorem deletionConnected {n : Nat} (G : RamseyC9.Graph n) (two : G.IsTwoConnected) :
    DeletionConnected (actual G) := by
  classical
  intro excluded
  let W := ↥({excluded}ᶜ : Set (Fin n))
  let J := (actual G).induce ({excluded}ᶜ : Set (Fin n))
  obtain ⟨w,wne⟩ : ∃ w : Fin n,w≠excluded := by
    by_contra! all
    exact (Nat.not_le_of_gt (show 1<n from by have := two.1;omega))
      (by simpa using Fintype.card_le_of_injective (f:=fun _ : Fin n=>()) (fun a b _=>
        (all a).trans (all b).symm))
  let : Nonempty W := ⟨⟨w,wne⟩⟩
  change J.Connected
  apply SimpleGraph.Connected.mk
  intro a b
  obtain ⟨d,P,safe⟩ := two.2 excluded a.val b.val a.property b.property
  let f (i : Fin (d+1)) : W := ⟨P.vertex i,safe i⟩
  let L := List.ofFn f
  have nonempty : L≠[] := by intro h;have t := congrArg List.length h; simp [L] at t
  have chain : L.IsChain J.Adj := by
    rw [List.isChain_iff_getElem]
    intro i room
    have len : L.length=d+1 := List.length_ofFn
    have adj := P.consecutive ⟨i,by omega⟩
    simp only [L,List.getElem_ofFn]
    change G.Adj (P.vertex ⟨i,by omega⟩) (P.vertex ⟨i+1,by omega⟩)
    exact adj
  let path := Walk.ofSupport L nonempty chain
  have fst : L.head nonempty=a := by
    apply Subtype.ext
    rw [←List.getElem_zero]
    change ((List.ofFn f)[0]).val=a.val
    rw [List.getElem_ofFn]
    exact P.first
  have lst : L.getLast nonempty=b := by
    apply Subtype.ext
    rw [List.getLast_eq_getElem]
    change ((List.ofFn f)[(List.ofFn f).length-1]).val=b.val
    rw [List.getElem_ofFn]
    have atLast : (⟨(List.ofFn f).length-1,by simp⟩ : Fin (d+1))=Fin.last d := by
      apply Fin.ext
      simp
    change P.vertex ⟨(List.ofFn f).length-1,by simp⟩=b.val
    rw [atLast]
    exact P.last
  exact (path.copy fst lst).reachable

private theorem boundedCycles {n : Nat} (G : RamseyC9.Graph n) (bound : ¬G.HasCycleAtLeast 13) :
    CycleCeiling (actual G) := by
  intro v P cycle
  by_contra! long
  apply bound
  let f (i : Fin P.length) := P.getVert i.val
  refine ⟨P.length,long,f,?_,?_⟩
  · intro i j eq
    have ih : i.val∈{k | k≤P.length-1} := by change i.val≤P.length-1; omega
    have jh : j.val∈{k | k≤P.length-1} := by change j.val≤P.length-1; omega
    exact Fin.ext (cycle.getVert_injOn' ih jh eq)
  intro i
  have adjacent : G.Adj (P.getVert i.val) (P.getVert (i.val+1)) := P.adj_getVert_succ i.isLt
  by_cases interior : i.val+1<P.length
  · have nextEq : (RamseyC9.cycleStep i 1).val=i.val+1 := Nat.mod_eq_of_lt interior
    simpa only [f,nextEq] using adjacent
  have last : i.val+1=P.length := by omega
  have nextEq : (RamseyC9.cycleStep i 1).val=0 := by
    change (i.val+1)%P.length=0
    rw [last,Nat.mod_self]
  have close : P.getVert (i.val+1)=P.getVert 0 :=
    (congrArg P.getVert last).trans (P.getVert_length.trans P.getVert_zero.symm)
  simpa only [f,nextEq,close] using adjacent

private theorem all_small {n : Nat} (G : SimpleGraph (Fin n))
    (large : 3≤n) (deletion : DeletionConnected G) :
    ∀ S : Set (Fin n),S.ncard<2 → (G.induce Sᶜ).Connected := by
  classical
  intro S size
  by_cases empty : S=∅
  · subst S
    let W := ↥((∅ : Set (Fin n))ᶜ)
    let J := G.induce ((∅ : Set (Fin n))ᶜ)
    let : Nonempty W := ⟨⟨⟨0,by omega⟩,by simp⟩⟩
    change J.Connected
    apply SimpleGraph.Connected.mk
    intro a b
    obtain ⟨z,za,zb⟩ : ∃ z : Fin n,z≠a.val ∧ z≠b.val := by
      by_contra! no
      have sub : (Finset.univ : Finset (Fin n))⊆{a.val,b.val} := by
        intro z _
        by_cases h : z=a.val
        · simp [h]
        simp [no z h]
      have count := Finset.card_le_card sub
      have cap := Finset.card_insert_le a.val ({b.val} : Finset (Fin n))
      simp at cap count
      omega
    obtain ⟨P⟩ := deletion z ⟨a.val,za.symm⟩ ⟨b.val,zb.symm⟩
    let f : (G.induce ({z}ᶜ : Set (Fin n))) →g J :=
      ⟨fun v=>⟨v.val,by simp⟩,fun e=>e⟩
    exact (P.map f).reachable
  have one : S.ncard=1 := by
    have positive : S.ncard≠0 := fun z=>empty ((Set.ncard_eq_zero).mp z)
    omega
  obtain ⟨v,rfl⟩ := Set.ncard_eq_one.mp one
  exact deletion v

theorem stability (base : Order15.{0}) (terminal : StopsBefore15.{0}) :
    C13StableClosesNineteen.Stability := by
  intro n lower upper G connected enough no13
  have deletion := deletionConnected G connected
  have ceiling : CycleCeiling (actual G) := boundedCycles G no13
  have vertices : Fintype.card (Fin n)=n := Fintype.card_fin n
  have edges : 5*Fintype.card (Fin n)-12<(actual G).edgeSet.ncard := by
    rw [vertices,density]
    omega
  obtain ⟨K⟩ := recruit base terminal (actual G) (by omega) (by omega) deletion ceiling edges
  obtain ⟨S,hs,safe⟩ := C13F0Stable.stable_set (actual G) K
    (all_small (actual G) (by omega) deletion) ceiling
  exact ⟨S,by omega,safe⟩

#check stability
#print axioms stability
end Erdos556External.C13StabilityOnColourBlocks
