module
import all Odd58LateCutNumbers
import all Odd58HeadCuts
import all Erdos556External.SeparatorCreditActual

namespace Erdos556External.Odd58LateConnectivity

open SimpleGraph Erdos556 RamseyC9 Odd58Ramp Odd58LateCap Odd58LateCutNumbers
set_option autoImplicit false

private theorem paid {N : Nat} (G : Graph N) {core side : List (Fin N)}
    (once : side.Nodup) (inside : core.Sublist side)
    (bound : G.edgeCountIn side≤cap side.length) :
    G.edgeCountIn side+credit core.length side.length≤cap side.length+G.edgeCountIn core := by
  unfold credit
  have smaller := EdgeDeficitBudget.edges_partition G core (List.Nodup.sublist inside once)
  have larger := EdgeDeficitBudget.edges_partition G side once
  have retained := EdgeDeficitBudget.sublist_edges (EdgeDeficitBudget.missing G) inside
  exact SeparatorCreditArithmetic.lift_credit bound (by omega)

/-- No set of fewer than 30 vertices separates the actual late C117
colour core. -/
theorem connected_core
    (colour : Erdos556.EdgeColouring (8*58+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (K : Core 58 (colourGraph colour sym c)) (late : 240≤K.vertices.length) :
    ∀ D : Set {v : Fin (8*58+1) // v∈K.vertices},D.ncard<30 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  have top : s≤465 := K.upper
  let δ := (s+3)/4+(if Odd58Ramp.seven 58 s then 7 else 8)
  have degree (x : Fin (8*58+1)) (inCore : x∈K.vertices) :
      δ≤G.degreeIn K.vertices x := by
    have floor := K.minimum (by omega) x inCore
    rw [Odd58LateCap.late_degree (by omega : 240≤K.vertices.length)] at floor
    exact floor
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
  have aBound : G.edgeCountIn (A++S)≤cap (A++S).length :=
    K.proper (A++S) (List.nodup_append.mp full).1 aSmall
  have bBound : G.edgeCountIn (S++B)≤cap (S++B).length :=
    K.proper (S++B) (List.nodup_append.mp reassoc).2.1 bSmall
  have glued := SeparatorCreditActual.glued_two G A S B separated
  rw [G.edgeCountIn_perm cover] at glued
  have expected := covers (s:=s) (t:=S.length) (a:=(A++S).length) (b:=(S++B).length) late top few
    (by change δ+1≤(A++S).length;simpa only [List.length_append] using sideA)
    (by change δ+1≤(S++B).length;rw [List.length_append];omega)
    (by simp only [List.length_append];omega)
  have payA : G.edgeCountIn (A++S)+credit S.length (A++S).length≤
      cap (A++S).length+G.edgeCountIn S :=
    paid G (List.nodup_append.mp full).1 (List.sublist_append_right _ _) aBound
  have payB : G.edgeCountIn (S++B)+credit S.length (S++B).length≤
      cap (S++B).length+G.edgeCountIn S :=
    paid G (List.nodup_append.mp reassoc).2.1 (List.sublist_append_left _ _) bBound
  have strict := K.above
  change cap s<G.edgeCountIn K.vertices at strict
  rw [Nat.max_def] at expected
  split at expected <;> omega

#print axioms connected_core
end Erdos556External.Odd58LateConnectivity
