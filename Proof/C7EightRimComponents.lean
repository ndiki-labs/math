module
import all C7EightRimContacts
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The cost of the actual exterior components of a longest eight-rim.
Pairwise contact bounds are summed inside each connected component. -/
namespace Erdos556External.C7EightRimComponents

open RamseyC9 ExteriorBlockReduction C7EightRimContacts
open C13PathsOnDisjointSets (On)
open SimpleGraph
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev Component (G : Graph 13) := (exterior G).ConnectedComponent

noncomputable def vertices {G : Graph 13} (C : Component G) : Finset (Fin 5) :=
  Finset.univ.filter (fun x=>x∈C.supp)

private theorem member {G : Graph 13} (C : Component G) (x : Fin 5) :
    x∈vertices C ↔ (exterior G).connectedComponentMk x=C := by
  simp [vertices,ConnectedComponent.mem_supp_iff]

private theorem in_support {G : Graph 13} (C : Component G) (x : Fin 5) :
    x∈vertices C ↔ x∈C.supp := by simp [vertices]

private noncomputable def cost (G : Graph 13) (u : Fin 5) : Nat :=
  (exterior G).degree u+2*(contacts G u).card

private theorem degree_component {G : Graph 13} (C : Component G) :
    (∑ x∈vertices C,(exterior G).degree x)=2*C.toSimpleGraph.edgeFinset.card := by
  classical
  let H := exterior G
  let T := C.toSimpleGraph
  let inc : ↥C ↪ Fin 5 := ⟨Subtype.val,Subtype.val_injective⟩
  have locations (x : ↥C) : (T.neighborFinset x).map inc=H.neighborFinset x.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨w,mem,rfl⟩ := Finset.mem_map.mp hz
      exact (SimpleGraph.mem_neighborFinset H _ _).mpr
        ((C.toSimpleGraph_adj x.property w.property).mp ((SimpleGraph.mem_neighborFinset T _ _).mp mem))
    intro hz
    have edge := (SimpleGraph.mem_neighborFinset H _ _).mp hz
    have inside : z∈C.supp := C.mem_supp_of_adj_mem_supp x.property edge
    exact Finset.mem_map.mpr ⟨⟨z,inside⟩,
      (SimpleGraph.mem_neighborFinset T _ _).mpr
        ((C.toSimpleGraph_adj x.property inside).mpr edge),rfl⟩
  have same (x : ↥C) : T.degree x=H.degree x.val := by
    have sum := congrArg Finset.card (locations x)
    rwa [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.card_neighborFinset_eq_degree] at sum
  have total := SimpleGraph.sum_degrees_eq_twice_card_edges T
  simp_rw [same] at total
  have exactSum : (∑ x : ↥C,H.degree x.val)=2*T.edgeFinset.card := total
  exact (Finset.sum_subtype (vertices C) (in_support C) (fun v=>H.degree v)).trans exactSum

private theorem positive_size {G : Graph 13} (C : Component G) : 0<(vertices C).card := by
  apply Finset.card_pos.mpr
  obtain ⟨x,hx⟩ := C.nonempty_supp
  exact ⟨x,(in_support C x).mpr hx⟩

theorem exact_size {G : Graph 13} (C : Component G) : Fintype.card ↥C=(vertices C).card := by
  rw [←Fintype.card_coe (vertices C)]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x=>(in_support C x).symm))

private theorem pair {G : Graph 13} (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9)
    (C : Component G) {u v : Fin 5} (hu : u∈vertices C) (hv : v∈vertices C) (distinct : u≠v) :
    (contacts G u).card+(contacts G v).card≤4 := by
  have reachable := C.reachable_of_mem_supp ((in_support C u).mp hu) ((in_support C v).mp hv)
  obtain ⟨P,simple,_⟩ := reachable.exists_path_of_dist
  have positive : 0<P.length := by
    by_contra! zero
    exact distinct (simple.nil_iff_eq.mp (Walk.length_eq_zero_iff.mp (by omega : P.length=0)))
  let Q := lift G P simple
  have size : P.length<5 := by
    let f (i : Fin (P.length+1)) := P.getVert i.val
    have one : Function.Injective f := by
      intro i j eq
      exact Fin.ext (simple.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) eq)
    have bound := Fintype.card_le_of_injective f one
    simp only [Fintype.card_fin] at bound
    omega
  exact pair_cap G ham absent long (k:=⟨P.length,size⟩) positive Q

private theorem sum_pair {G : Graph 13} (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9)
    (C : Component G) (big : 2≤(vertices C).card) :
    (∑ x∈vertices C,(contacts G x).card)≤2*(vertices C).card := by
  classical
  let S := vertices C
  let w (x : Fin 5) := (contacts G x).card
  by_cases light : ∀ x∈S,w x≤2
  · have bound := Finset.sum_le_sum light
    simpa [S,Nat.mul_comm] using bound
  push Not at light
  obtain ⟨x,hx,heavy⟩ := light
  by_cases exactly : S.card=2
  · obtain ⟨a,b,different,eq⟩ := Finset.card_eq_two.mp exactly
    have ha : a∈vertices C := by change a∈S;rw [eq];simp
    have hb : b∈vertices C := by change b∈S;rw [eq];simp
    have load := pair ham absent long C ha hb different
    change (∑ x∈S,w x)≤2*S.card
    rw [exactly,eq,Finset.sum_insert (by simpa using different),Finset.sum_singleton]
    exact load
  have stock : ∀ y∈S.erase x,w y≤1 := by
    intro y hy
    have bill := pair ham absent long C hx (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1.symm
    change w x+w y≤4 at bill
    omega
  have bound := Finset.sum_le_sum stock
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
  have e := Finset.card_erase_add_one hx
  have parts := Finset.sum_erase_add _ w hx
  have paid : w x≤4 := cap G ham absent long x
  change (∑ x∈S,w x)≤2*S.card
  change 2≤S.card at big
  omega

def FullyJoined {G : Graph 13} (C : Component G) : Prop :=
  ∀ u∈vertices C,∀ v∈vertices C,u≠v →
    ∃ P : (exterior G).Walk u v,P.IsPath ∧ P.length=3

private theorem small_charge {G : Graph 13} (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9)
    (C : Component G) (across : FullyJoined C) :
    (∑ x∈vertices C,(contacts G x).card)≤max 4 (vertices C).card := by
  classical
  let S := vertices C
  let w (x : Fin 5) := (contacts G x).card
  by_cases light : ∀ x∈S,w x≤1
  · have sum := Finset.sum_le_sum light
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
    exact sum.trans (le_max_right _ _)
  push Not at light
  obtain ⟨x,hx,heavy⟩ := light
  have zero (y : Fin 5) (hy : y∈S.erase x) : w y=0 := by
    by_contra! no
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<w y by omega)
    have different := (Finset.mem_erase.mp hy).1
    obtain ⟨P,simple,len⟩ := across x hx y (Finset.mem_erase.mp hy).2 different.symm
    have lifted : On G 3 (outside x) (outside y) (Set.range outside) := len ▸ lift G P simple
    have same (a : Fin 8) (ha : a∈contacts G x) : a=b :=
      long_coincides 3 a b (by decide) (compatible ham absent long (k:=3) lifted ha hb)
    have impossible : (contacts G x).card≤1 := Finset.card_le_one.mpr
      (fun a ha c hc=>(same a ha).trans (same c hc).symm)
    change 1<w x at heavy
    exact (not_le_of_gt heavy) impossible
  have remains : (∑ y∈S.erase x,w y)=0 := Finset.sum_eq_zero (fun y hy=>zero y hy)
  have parts := Finset.sum_erase_add _ w hx
  rw [remains,Nat.zero_add] at parts
  change (∑ y∈S,w y)≤max 4 S.card
  rw [←parts]
  exact (cap G ham absent long x).trans (le_max_left _ _)

theorem ledger (G : Graph 13) (ham : ∀ i,(core G).Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (long : ¬G.HasCycleAtLeast 9)
    (hasEdge : ∃ u v,(exterior G).Adj u v)
    (densePaths : ∀ C : Component G,
      ((vertices C).card=4 ∧ 6≤C.toSimpleGraph.edgeFinset.card) ∨
      ((vertices C).card=5 ∧ 8≤C.toSimpleGraph.edgeFinset.card) → FullyJoined C) :
    (exterior G).edgeFinset.card+(∑ u : Fin 5,(contacts G u).card)≤17 := by
  classical
  let H := exterior G
  let : Fintype (Component G) := Fintype.ofFinite _
  let singleton (C : Component G) : Nat := if (vertices C).card=1 then 0 else 1
  have localBound (C : Component G) : (∑ x∈vertices C,cost G x)+6*singleton C≤
      8*(vertices C).card := by
    have positive := positive_size C
    have atMost : (vertices C).card≤5 := by simpa using Finset.card_le_univ (vertices C)
    have capE := C.toSimpleGraph.card_edgeFinset_le_card_choose_two
    rw [exact_size C] at capE
    have costEq : (∑ x∈vertices C,cost G x)=
        2*C.toSimpleGraph.edgeFinset.card+2*(∑ x∈vertices C,(contacts G x).card) := by
      unfold cost
      rw [Finset.sum_add_distrib,Finset.mul_sum,degree_component C]
    rw [costEq]
    by_cases solo : (vertices C).card=1
    · have none : C.toSimpleGraph.edgeFinset.card=0 := by
        rw [solo,show Nat.choose 1 2=0 from by decide] at capE
        omega
      have limit (x : Fin 5) (_ : x∈vertices C) : (contacts G x).card≤4 := cap G ham absent long x
      have pay := Finset.sum_le_sum limit
      simp only [Finset.sum_const,Nat.nsmul_eq_mul,solo] at pay
      simp [none,solo,singleton]
      omega
    have charge := sum_pair ham absent long C (by omega)
    simp only [singleton,solo,ite_false]
    have order : (vertices C).card=2 ∨ (vertices C).card=3 ∨
        (vertices C).card=4 ∨ (vertices C).card=5 := by omega
    rcases order with ord|ord|ord|ord
    · rw [ord,show Nat.choose 2 2=1 from by decide] at capE
      omega
    · rw [ord,show Nat.choose 3 2=3 from by decide] at capE
      omega
    · by_cases high : 6≤C.toSimpleGraph.edgeFinset.card
      · have highCharge := small_charge ham absent long C (densePaths C (.inl ⟨ord,high⟩))
        rw [ord,show Nat.choose 4 2=6 from by decide] at capE
        rw [ord,show max 4 4=4 from by decide] at highCharge
        omega
      omega
    by_cases high : 8≤C.toSimpleGraph.edgeFinset.card
    · have highCharge := small_charge ham absent long C (densePaths C (.inr ⟨ord,high⟩))
      rw [ord,show Nat.choose 5 2=10 from by decide] at capE
      rw [ord,show max 4 5=5 from by decide] at highCharge
      omega
    omega
  have fibre (C : Component G) :
      (Finset.univ : Finset (Fin 5)).filter (fun x=>H.connectedComponentMk x=C)=vertices C := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (member C x).symm
  have allCosts := Finset.sum_fiberwise (Finset.univ : Finset (Fin 5)) H.connectedComponentMk (cost G)
  simp_rw [fibre] at allCosts
  have population := Finset.sum_fiberwise (Finset.univ : Finset (Fin 5)) H.connectedComponentMk
    (fun _=>(1:Nat))
  simp_rw [fibre,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Finset.card_univ,Fintype.card_fin] at population
  have scope := Finset.sum_le_sum fun C (_ : C∈(Finset.univ : Finset (Component G)))=>localBound C
  rw [Finset.sum_add_distrib,allCosts,←Finset.mul_sum,←Finset.mul_sum,population] at scope
  have charge : 1≤∑ C : Component G,singleton C := by
    obtain ⟨u,v,edge⟩ := hasEdge
    let C := H.connectedComponentMk u
    have hereU : u∈vertices C := (member C u).mpr rfl
    have hereV : v∈vertices C := (in_support C v).mpr
      (C.mem_supp_of_adj_mem_supp ((in_support C u).mp hereU) edge)
    have larger := Finset.one_lt_card.mpr ⟨u,hereU,v,hereV,edge.ne⟩
    have one : singleton C=1 := by unfold singleton;rw [ite_eq_right (by omega)]
    rw [←one]
    exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ C)
  have whole : (∑ u : Fin 5,cost G u)=
      2*H.edgeFinset.card+2*(∑ u : Fin 5,(contacts G u).card) := by
    unfold cost
    rw [Finset.sum_add_distrib,Finset.mul_sum,SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [whole] at scope
  change H.edgeFinset.card+_≤17
  omega

#print axioms ledger
end Erdos556External.C7EightRimComponents
