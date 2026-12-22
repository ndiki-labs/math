module
import all Odd29Numbers
import all Odd35HeadCuts
import all Odd29HybridCuts

namespace Erdos556External.Odd29LateConnectivity

open SimpleGraph Erdos556 RamseyC9 Odd29Ramp Odd29LateRows
set_option autoImplicit false

/-- The late C59 colour core retains the connectivity required at its order. -/
theorem connected_core {m : Nat} (lo : 29≤m) (hi : m≤29)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (late : 4*m+4≤K.vertices.length) :
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  classical
  have exactM : m=29 := by omega
  subst m
  let G := colourGraph colour sym c
  let s := K.vertices.length
  have top : s≤8*29+1 := K.upper
  let δ := minimumDegree 29 s
  have degree (x : Fin (8*29+1)) (inCore : x∈K.vertices) :
      δ≤G.degreeIn K.vertices x := K.minimum (by omega) x inCore
  have maxLinks : links K.vertices.length≤26 := by unfold links; split_ifs <;> omega
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
    (InitialCoreConnectivity.actualGraph G) K.vertices K.distinct (by omega)
  intro S A B few cover first last separated
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil B last
  have dx := degree x (cover.subset (List.mem_append_left B (List.mem_append_left S hx)))
  have dy := degree y (cover.subset (List.mem_append_right (A++S) hy))
  have sideA := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices A S B cover separated x hx dx
  have rotate : (B++S++A).Perm (A++(B++S)) := List.perm_append_comm
  have swap : (B++S).Perm (S++B) := List.perm_append_comm
  have exchanged : (B++S++A).Perm (A++S++B) := by
    simpa only [List.append_assoc] using rotate.trans (swap.append_left A)
  have sideB := ActualSeparatorBudget.side_order_of_actual_degree G K.vertices B S A
    (exchanged.trans cover) (fun u hu v hv edge=>separated v hv u hu (G.symmetric edge)) y hy dy
  have mass := cover.length_eq
  simp only [List.length_append] at mass
  have aPos := List.length_pos_of_mem hx
  have bPos := List.length_pos_of_mem hy
  have aSmall : (A++S).length<s := by rw [List.length_append];omega
  have bSmall : (S++B).length<s := by rw [List.length_append];omega
  have full := cover.nodup_iff.mpr K.distinct
  have reassoc : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using full
  have aBound : G.edgeCountIn (A++S)≤ceiling 29 (A++S).length :=
    K.proper (A++S) (List.nodup_append.mp full).1 aSmall
  have bBound : G.edgeCountIn (S++B)≤ceiling 29 (S++B).length :=
    K.proper (S++B) (List.nodup_append.mp reassoc).2.1 bSmall
  have expected := Odd29Numbers.late_covers (s:=s) (t:=S.length) (a:=(A++S).length) (b:=(S++B).length) lo hi late top few
    (by change δ+1≤(A++S).length;simpa only [List.length_append] using sideA)
    (by change δ+1≤(S++B).length;rw [List.length_append];omega)
    (by simp only [List.length_append];omega)
  have avoid : ¬ExteriorBlockReduction.ContainsExact G 59 := by
    rintro ⟨vertices,distinct,edges⟩
    exact absence ⟨vertices,distinct,c,fun i=>(edges i).2⟩
  have degreeEach (x : Fin (8*29+1)) (inside : x∈A++S++B) :
      δ≤G.degreeIn (A++S++B) x := by
    rw [show G.degreeIn (A++S++B) x=G.degreeIn K.vertices x from cover.countP_eq _]
    exact degree x (cover.subset inside)
  have bound := Odd29HybridCuts.actual G A S B full separated degreeEach aBound bBound avoid expected
  rw [G.edgeCountIn_perm cover] at bound
  exact (not_lt_of_ge bound) K.above

#print axioms connected_core
end Erdos556External.Odd29LateConnectivity
