module
import all C7ThirteenElevenRim
import all C7SmallOrderExtremal

/-! The order-thirteen extremal obligation reduces to one actual
two-connected block, with longest cycle of length eight through ten. -/
namespace Erdos556External.C7ThirteenFrontier

open RamseyC9 ExteriorBlockReduction C7SmallCircumference
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem core_extends (G : Graph 13) (f : Fin 12  →  Fin 13) (inj : Function.Injective f)
    (core : (G.induced f).Bipartite)
    (single : ∀ w,(∀ i,f i≠w) → ∀ i j,G.Adj w (f i) → G.Adj w (f j) → i=j) :
    G.Bipartite := by
  classical
  obtain ⟨p,proper⟩ := core
  let S := Finset.univ.map (⟨f,inj⟩ : Fin 12 ↪ Fin 13)
  have size : S.card=12 := by simp [S]
  obtain ⟨w,_,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card<(Finset.univ : Finset (Fin 13)).card by simp [size])
  have distinct (i : Fin 12) : f i≠w := fun eq=>fresh (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
  let u : Fin 13 → Fin 13 := Fin.lastCases w f
  have one : Function.Injective u := by
    intro i j eq
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · rename_i j
      simp only [u,Fin.lastCases_castSucc,Fin.lastCases_last] at eq
      exact (distinct j eq.symm).elim
    · rename_i i
      simp only [u,Fin.lastCases_castSucc,Fin.lastCases_last] at eq
      exact (distinct i eq).elim
    simp only [u,Fin.lastCases_castSucc] at eq
    exact congrArg Fin.castSucc (inj eq)
  let P := fun i : Fin 12=>G.Adj w (f i)
  let tag := if h : ∃ i,P i then !(p (Classical.choose h)) else false
  have different (i : Fin 12) (hi : G.Adj w (f i)) : tag≠p i := by
    unfold tag
    rw [dite_eq_left (show ∃ j,P j from ⟨i,hi⟩)]
    have close := Classical.choose_spec (show ∃ j,P j from ⟨i,hi⟩)
    have eq := single w distinct _ i close hi
    rw [eq]
    cases p i <;> decide
  let relabel := Equiv.ofBijective u ⟨one,Finite.surjective_of_injective one⟩
  let q : Fin 13 → Bool := Fin.lastCases tag p
  refine ⟨q∘relabel.symm,?_⟩
  have locally (i j : Fin 13) (edge : G.Adj (u i) (u j)) : q i≠q j := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact (G.loopless _ edge).elim
    · rename_i j
      simpa only [u,q,Fin.lastCases_last,Fin.lastCases_castSucc] using different j (by
        simpa only [u,Fin.lastCases_last,Fin.lastCases_castSucc] using edge)
    · rename_i i
      simpa only [u,q,Fin.lastCases_last,Fin.lastCases_castSucc] using (different i (by
        simpa only [u,Fin.lastCases_last,Fin.lastCases_castSucc] using G.symmetric edge)).symm
    rename_i i j
    have inside : (G.induced f).Adj i j := by
      change G.Adj (f i) (f j)
      simpa only [u,Fin.lastCases_castSucc] using edge
    simpa only [q,Fin.lastCases_castSucc] using proper i j inside
  intro a b edge
  apply locally
  change G.Adj (relabel (relabel.symm a)) (relabel (relabel.symm b))
  simpa using edge

private theorem minor_block {n : Nat} (H : Graph n) (order : n≤11)
    (absent : ¬ContainsExact H 7) : H.edgeCount≤room (n-1) := by
  by_cases under : n≤6
  · have limit := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound) H (List.finRange n)
    rw [Graph.edgeCountIn_finRange,List.length_finRange] at limit
    have num : ∀ i : Fin 7,Nat.choose i.val 2≤room (i.val-1) := by decide +kernel
    exact limit.trans (num ⟨n,by omega⟩)
  by_cases bip : H.Bipartite
  · have num : ∀ i : Fin 12, 7 ≤ i.val → i.val*i.val/4 ≤ room (i.val-1) := by decide +kernel
    exact (Graph.edgeCount_le_quarter_of_bipartite bip).trans (num ⟨n,by omega⟩ (by change 7≤n;omega))
  exact C7SmallOrderExtremal.nonbipartite_cap H (by omega) (by omega) bip absent

private theorem room_add :
    ∀ a b : Fin 13,a.val+b.val≤12 → room a.val+room b.val≤room (a.val+b.val) := by decide +kernel

private theorem room_mono :
    ∀ a b : Fin 13,a.val≤b.val → room a.val≤room b.val := by decide +kernel

private theorem large_block (G : Graph 13) (odd : ¬G.Bipartite) (absent : ¬ContainsExact G 7)
    (dense : 34≤G.edgeCount) : ∃ b : VertexSubset 13,b.order=13 ∧ (G.induced b.vertex).IsTwoConnected := by
  classical
  obtain ⟨D⟩ := G.exists_blockDecomposition
  let cost (B : VertexSubset 13) := B.order-1
  let paid (B : VertexSubset 13) := (G.induced B.vertex).edgeCount
  have absentIn (B : VertexSubset 13) : ¬ContainsExact (G.induced B.vertex) 7 :=
    fun h=>absent (exact_cycle_of_induced G B.vertex B.injective h)
  have total : (D.blocks.map paid).sum=G.edgeCount := D.edge_sum.symm
  have budget : (D.blocks.map cost).sum≤12 := D.vertex_budget
  by_cases big : ∃ b∈D.blocks,12≤b.order
  · obtain ⟨b,hb,width⟩ := big
    by_cases all : b.order=13
    · exact ⟨b,all,(D.connected b hb).resolve_left (by omega)⟩
    have order : b.order=12 := by have := b.order_le;omega
    have not_bip : ¬(G.induced b.vertex).Bipartite := by
      cases b with
      | mk s f inj =>
        change s=12 at order
        subst s
        intro bip
        apply odd (core_extends G f inj bip ?_)
        intro w outside i j hi hj
        exact D.outside_attachment _ hb w outside i j hi hj
    have capB := C7SmallOrderExtremal.nonbipartite_cap (G.induced b.vertex) (by omega) (by omega) not_bip (absentIn b)
    change paid b≤room (b.order-1) at capB
    rw [order,show room (12-1)=31 by decide] at capB
    obtain ⟨L,R,split⟩ := List.append_of_mem hb
    have remain : ((L++R).map cost).sum≤1 := by
      rw [split,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at budget
      rw [List.map_append,List.sum_append]
      have one : cost b=11 := by simp [cost,order]
      rw [one] at budget
      omega
    have small (v : VertexSubset 13) (hv : v∈L++R) : paid v≤cost v := by
      have one := (List.le_sum_of_mem (List.mem_map_of_mem (f:=cost) hv)).trans remain
      have bound := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound)
        (G.induced v.vertex) (List.finRange v.order)
      rw [Graph.edgeCountIn_finRange,List.length_finRange] at bound
      have smallV : v.order≤2 := by change v.order-1≤1 at one;omega
      have check : ∀ t : Fin 3,Nat.choose t.val 2≤t.val-1 := by decide +kernel
      exact bound.trans (check ⟨v.order,by omega⟩)
    have tail := (List.sum_le_sum small).trans remain
    rw [List.map_append,List.sum_append] at tail
    rw [split,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at total
    omega
  have small (v : VertexSubset 13) (hv : v∈D.blocks) : paid v≤room (cost v) := by
    apply minor_block _ _ (absentIn v)
    by_contra! h
    exact big ⟨v,hv,h⟩
  have sum := List.sum_le_sum small
  have add (x y : Nat) (fit : x+y≤12) : room x+room y≤room (x+y) :=
    room_add ⟨x,by omega⟩ ⟨y,by omega⟩ (by exact fit)
  have pot := (c12BlockFact% Erdos556External.ExteriorBlockReduction.potential_sum)
    D.blocks cost room 12 (by decide) add budget
  have limit := room_mono ⟨(D.blocks.map cost).sum,by omega⟩ ⟨12,by decide⟩ budget
  have paidLimit := sum.trans (pot.trans limit)
  rw [total,show room 12=33 by decide] at paidLimit
  omega

theorem obstruction {G : Graph 13} (odd : ¬G.Bipartite) (avoid : ¬ContainsExact G 7)
    (edges : 34≤G.edgeCount) :
    ¬G.HasCycleAtLeast 11 ∧ G.HasCycleAtLeast 8 ∧
      ∃ b : VertexSubset 13,b.order=13 ∧ (G.induced b.vertex).IsTwoConnected := by
  have noTwelve : ¬G.HasCycleAtLeast 12 := fun h=>
    (Nat.not_lt_of_ge (C7ThirteenLongRim.long_rim_cap G odd h avoid)) (by omega)
  have noEleven : ¬G.HasCycleAtLeast 11 := by
    rintro ⟨k,lo,f,inj,edgesOnRim⟩
    by_cases long : 12≤k
    · exact noTwelve ⟨k,long,f,inj,edgesOnRim⟩
    have exactly : k=11 := by omega
    subst k
    have cap := C7ThirteenElevenRim.with_eleven G ⟨f,inj,edgesOnRim⟩ avoid
      (fun h=>noTwelve ⟨12,le_rfl,h⟩)
    omega
  have some : G.HasCycleAtLeast 7 := by
    by_contra no
    have cap := below_seven G (by decide) no
    rw [show room (13-1)=33 by decide] at cap
    omega
  obtain ⟨k,lo,w,inj,legs⟩ := some
  have h : 8≤k := by
    by_contra! small
    have eq : k=7 := by omega
    subst k
    exact avoid ⟨w,inj,legs⟩
  exact ⟨noEleven,⟨k,h,w,inj,legs⟩,large_block G odd avoid edges⟩

#print axioms obstruction
end Erdos556External.C7ThirteenFrontier
