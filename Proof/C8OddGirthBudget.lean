module
import all C8BipartiteCaps
import all Erdos556External.ActualOddBase

/-! Christian Hissibini, private. Decompose by genuine shortest odd
cycles and charge the induction's bipartite remainder by the exact caps. -/
namespace Erdos556External.C8OddGirthBudget
open Erdos556 RamseyC9 ExteriorBlockReduction ActualOddBase
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def NoOddBelow {n : Nat} (G : Graph n) (base : Nat) : Prop :=
  ∀ k,3≤k → k%2=1 → ContainsExact G k → base≤k

private def cutoff (skipPentagon : Bool) : Nat := if skipPentagon then 7 else 5

private def table (skipPentagon : Bool) (n : Nat) : Nat :=
  if skipPentagon then C8BipartiteCaps.cap n
  else ([0,0,1,2,4,6,9,12,15,18,21,26,31,36,41,46,53,60,67,74,81,90,99,108,117] : List Nat)[n]?.getD 0

private theorem table_bipartite (skip : Bool) {n : Nat} (hi : n≤24) :
    C8BipartiteCaps.cap n≤table skip n := by
  have all : ∀ skip : Bool,∀ n : Fin 25,C8BipartiteCaps.cap n.val≤table skip n.val := by decide +kernel
  exact all skip ⟨n,by omega⟩

private theorem table_step (skip : Bool) {n k : Nat} (hi : n≤24)
    (fits : k≤n) (odd : k%2=1) (long : cutoff skip≤k) :
    2*n-k+table skip (n-k)≤table skip n := by
  have all : ∀ skip : Bool,∀ n k : Fin 25,k.val≤n.val → k.val%2=1 → cutoff skip≤k.val →
      2*n.val-k.val+table skip (n.val-k.val)≤table skip n.val := by decide +kernel
  exact all skip ⟨n,by omega⟩ ⟨k,by omega⟩ fits odd long

private theorem table_final (skip : Bool) {n k : Nat} (low : 21≤n)
    (hi : n ≤ (if skip then 29 else 23))
    (fits : k≤n) (odd : k%2=1) (long : cutoff skip≤k) :
    2*n-k+table skip (n-k)<4*n+20 := by
  have all : ∀ skip : Bool,∀ n k : Fin 30,
      21≤n.val → n.val≤(if skip then 29 else 23) →
      k.val≤n.val → k.val%2=1 → cutoff skip≤k.val →
      2*n.val-k.val+table skip (n.val-k.val)<4*n.val+20 := by decide +kernel
  have room : n<30 := by cases skip <;> simp_all <;> omega
  exact all skip ⟨n,room⟩ ⟨k,by omega⟩ low hi fits odd long

private theorem cutoff_ge (skip : Bool) : 5≤cutoff skip := by cases skip <;> decide

theorem delete_shortest {n base : Nat} (G : Graph n) (baseGe : 5≤base)
    (avoidShort : NoOddBelow G base) (nonbipartite : ¬C8BipartiteClosure.Bipartite G) :
    ∃ k p : Nat,base≤k ∧ k%2=1 ∧ p+k=n ∧
      ∃ label : Fin p → Fin n,Function.Injective label ∧
        G.edgeCount≤2*n-k+(G.induced label).edgeCount := by
  classical
  obtain ⟨k,⟨cycle⟩⟩ :=
    (c9General% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) nonbipartite
  let f := (c9General% RamseyC9.Graph.ShortestOddCycle.cycle) cycle
  have injective := (c9General% RamseyC9.Graph.ShortestOddCycle.injective) cycle
  have rim := (c9General% RamseyC9.Graph.ShortestOddCycle.rim) cycle
  have parity := (c9General% RamseyC9.Graph.ShortestOddCycle.odd) cycle
  have ge := (c9General% RamseyC9.Graph.ShortestOddCycle.lengthGe) cycle
  have long := avoidShort k ge parity ⟨f,injective,rim⟩
  have five : 5≤k := by omega
  obtain ⟨out,distinct,fresh,_,perm,size⟩ := Graph.partition_around f injective
  let band := (List.finRange k).map f
  let label (i : Fin out.length) : Fin n := out[i.val]
  have once : Function.Injective label :=
    fun i j h=>Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt h)
  have listed : (List.finRange out.length).map label=out := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
  have onRim (x : Fin n) (hit : x∈band) : G.degreeIn band x≤2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
    change G.degreeIn ((List.finRange k).map f) (f i)≤2
    rw [G.cycle_degree_eq_contacts]
    exact (c9General% RamseyC9.Graph.ShortestOddCycle.rim_degree_le_two) cycle five i
  have rimCharge := CutEdgeBudget.row_sum_le band (G.degreeIn band) 2 onRim
  have rimSize : band.length=k := by simp [band]
  have internal := G.degree_sum band
  rw [rimSize] at rimCharge
  have across (x : Fin n) (hit : x∈out) : G.degreeIn band x≤2 := by
    change G.degreeIn ((List.finRange k).map f) x≤2
    rw [G.cycle_degree_eq_contacts]
    exact (c9General% RamseyC9.Graph.ShortestOddCycle.contacts_le_two) cycle five (fresh x hit)
  have outsideCharge := CutEdgeBudget.row_sum_le out (G.degreeIn band) 2 across
  have old := G.edgeCountIn_perm perm
  rw [Graph.edgeCountIn_finRange,Graph.edgeCountIn_append] at old
  change G.edgeCount=G.edgeCountIn out+G.edgeCountIn band+(out.map (G.degreeIn band)).sum at old
  have record : (G.induced label).edgeCount=G.edgeCountIn out := by
    rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced,listed]
  exact ⟨k,out.length,long,parity,by omega,label,once,by rw [record];omega⟩

private theorem small_cap (skip : Bool) :
    ∀ n, n≤24 → ∀ G : Graph n, NoOddBelow G (cutoff skip) → ¬ContainsExact G 8 →
      G.edgeCount≤table skip n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n previous =>
    intro hi G noShort absent
    by_cases bip : C8BipartiteClosure.Bipartite G
    · exact (C8BipartiteCaps.bipartite_cap G hi bip absent).trans (table_bipartite skip hi)
    obtain ⟨k,p,long,odd,size,f,once,edges⟩ := delete_shortest G (cutoff_ge skip) noShort bip
    let H := G.induced f
    have inherit : NoOddBelow H (cutoff skip) :=
      fun k low parity h=>noShort k low parity (exact_cycle_of_induced G f once h)
    have large := long.trans' (cutoff_ge skip)
    have cap := previous p (by omega) (by omega) H inherit
      (fun h=>absent (exact_cycle_of_induced G f once h))
    have pay := table_step skip hi (by omega) odd long
    change G.edgeCount≤2*n-k+H.edgeCount at edges
    rw [show n-k=p by omega] at pay
    omega

theorem contains_of_odd_girth (skip : Bool) {n : Nat} (G : Graph n) (low : 21≤n)
    (hi : n ≤ (if skip then 29 else 23)) (odd : ¬C8BipartiteClosure.Bipartite G)
    (noShort : NoOddBelow G (cutoff skip)) (dense : 4*n+20≤G.edgeCount) : ContainsExact G 8 := by
  by_contra absent
  obtain ⟨k,p,long,parity,size,f,once,edges⟩ := delete_shortest G (cutoff_ge skip) noShort odd
  let H := G.induced f
  have inherit : NoOddBelow H (cutoff skip) :=
    fun k low parity h=>noShort k low parity (exact_cycle_of_induced G f once h)
  have large := long.trans' (cutoff_ge skip)
  have roof : n≤29 := by cases skip <;> simp_all <;> omega
  have cap := small_cap skip p (by omega) H inherit
    (fun h=>absent (exact_cycle_of_induced G f once h))
  have pay := table_final skip low hi (by omega) parity long
  change G.edgeCount≤2*n-k+H.edgeCount at edges
  rw [show n-k=p by omega] at pay
  omega

structure Remaining : Prop where
  triangle : ∀ n (G : Graph n),21≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ContainsExact G 8
  latePentagon : ∀ n (G : Graph n),24≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ¬ContainsExact G 3 → ContainsExact G 5 → ContainsExact G 8

theorem ramsey_from_triangle_and_late_pentagon (remaining : Remaining) : RamseyProperty 8 29 := by
  apply C8BipartiteClosure.ramsey_of_nonbipartite
  intro n G low hi connected floor density odd
  by_cases tri : ContainsExact G 3
  · exact remaining.triangle n G low hi connected floor density tri
  by_cases pentagon : ContainsExact G 5
  · by_cases late : 24≤n
    · exact remaining.latePentagon n G late hi connected floor density tri pentagon
    apply contains_of_odd_girth false G low (by change n≤23;omega) odd _ density
    intro k lower parity cycle
    by_contra short
    have isTriangle : k=3 := by dsimp [cutoff] at short;omega
    exact tri (isTriangle ▸ cycle)
  apply contains_of_odd_girth true G low hi odd _ density
  intro k lower parity cycle
  by_contra short
  have choices : k=3 ∨ k=5 := by dsimp [cutoff] at short;omega
  rcases choices with rfl|rfl
  · exact tri cycle
  exact pentagon cycle

#print axioms delete_shortest
#print axioms contains_of_odd_girth
#print axioms ramsey_from_triangle_and_late_pentagon
end Erdos556External.C8OddGirthBudget
