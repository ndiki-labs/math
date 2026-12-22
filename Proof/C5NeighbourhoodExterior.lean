module
import all C5NeighbourhoodDegree

/-! Christian Hissibini, private. Exterior attachment restrictions
around one actual vertex in a pentagon-free graph. -/
namespace Erdos556External.C5NeighbourhoodExterior

open RamseyC12 C12ShortCircumference C12RimSplice
set_option autoImplicit false

private theorem cycle {n : Nat} (G : Graph n) (a b c d e : Fin n)
    (ab : (relation G).Adj a b) (bc : (relation G).Adj b c)
    (cd : (relation G).Adj c d) (de : (relation G).Adj d e) (ea : (relation G).Adj e a)
    (ac : a≠c) (ad : a≠d) (bd : b≠d) (be : b≠e) (ce : c≠e) :
    G.ContainsCycle 5 := by
  let H := relation G
  have ne {x y : Fin n} (edge : H.Adj x y) : x≠y :=
    fun eq=>H.loopless y (eq ▸ edge)
  have ab' := ne ab
  have bc' := ne bc
  have cd' := ne cd
  have de' := ne de
  have ea' := ne ea
  let vertices : Fin 5→Fin n := ![a,b,c,d,e]
  have once : Function.Injective vertices := by
    intro x y equal
    fin_cases x <;> fin_cases y <;>
      simp_all [vertices,Ne.symm ab',Ne.symm bc',Ne.symm cd',Ne.symm de',Ne.symm ea',
        Ne.symm ac,Ne.symm ad,Ne.symm bd,Ne.symm be,Ne.symm ce]
  apply (exact_iff G).mp
  refine ⟨vertices,once,?_⟩
  intro i
  fin_cases i
  · exact ab
  · exact bc
  · exact cd
  · exact de
  exact ea

def row {n : Nat} (G : Graph n) (v x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun c=>G.adj v c=true ∧ G.adj x c=true)

theorem no_edge {n : Nat} (G : Graph n) (v : Fin n) {x y : Fin n}
    (avoid : ¬G.ContainsCycle 5) (outsideX : ¬(relation G).Adj v x)
    (outsideY : ¬(relation G).Adj v y) (notX : v≠x) (notY : v≠y)
    (many : 2≤(row G v x).card) (some : (row G v y).Nonempty) :
    ¬(relation G).Adj x y := by
  intro link
  obtain ⟨b,hb⟩ := some
  obtain ⟨a,ha,apart⟩ := Finset.exists_mem_ne (by omega : 1<(row G v x).card) b
  have ab : a≠b := apart
  have va : (relation G).Adj v a := (Finset.mem_filter.mp ha).2.1
  have vb : (relation G).Adj v b := (Finset.mem_filter.mp hb).2.1
  have xa : (relation G).Adj x a := (Finset.mem_filter.mp ha).2.2
  have yb : (relation G).Adj y b := (Finset.mem_filter.mp hb).2.2
  have ay : a≠y := fun h=>outsideY (h ▸ va)
  have xb : x≠b := fun h=>outsideX (h.symm ▸ vb)
  exact avoid <| cycle G v a x y b va ((relation G).symmetric xa) link yb ((relation G).symmetric vb)
    notX notY ay ab xb

theorem isolate_neighbours {n : Nat} (G : Graph n) (v : Fin n) {x a : Fin n}
    (avoid : ¬G.ContainsCycle 5) (outsideX : ¬(relation G).Adj v x)
    (notX : v≠x) (many : 3≤(row G v x).card) (contact : a∈row G v x) :
    ∀ b,(relation G).Adj v b → ¬(relation G).Adj a b := by
  intro b vb ab
  classical
  have bApart : x≠b := fun h=>outsideX (h.symm ▸ vb)
  have xa : (relation G).Adj x a := (Finset.mem_filter.mp contact).2.2
  have keep : (((row G v x).erase a).erase b).Nonempty := by
    have decrease (T : Finset (Fin n)) (u : Fin n) : T.card≤(T.erase u).card+1 := by
      by_cases member : u∈T
      · rw [Finset.card_erase_of_mem member];omega
      rw [Finset.erase_eq_of_notMem member];omega
    have first := decrease (row G v x) a
    have second := decrease ((row G v x).erase a) b
    exact Finset.card_pos.mp (by omega)
  obtain ⟨c,hc⟩ := keep
  obtain ⟨cb,hc⟩ := Finset.mem_erase.mp hc
  obtain ⟨ca,linked⟩ := Finset.mem_erase.mp hc
  have vc : (relation G).Adj v c := (Finset.mem_filter.mp linked).2.1
  have xc : (relation G).Adj x c := (Finset.mem_filter.mp linked).2.2
  have va : (relation G).Adj v a := (Finset.mem_filter.mp contact).2.1
  have av : v≠a := fun eq=>(relation G).loopless a (eq ▸ va)
  exact avoid <| cycle G v c x a b vc ((relation G).symmetric xc) xa ab ((relation G).symmetric vb)
    notX av ca cb bApart

set_option pp.fullNames true in
#check @no_edge
#print axioms no_edge
#print axioms isolate_neighbours

end Erdos556External.C5NeighbourhoodExterior
