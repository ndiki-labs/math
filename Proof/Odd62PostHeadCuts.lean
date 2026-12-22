module
import all Odd62PostHeadConnected
import all Odd62LateCuts
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.SeparatorCreditActual

/-! The narrow surplus-eight window uses credit for the actual separator. -/
namespace Erdos556External.Odd62PostHeadCuts

open SimpleGraph Erdos556 RamseyC9 Odd62Ramp
open Odd62LateCuts (exactCap)
set_option autoImplicit false

def credit (m t s : Nat) : Nat :=
  SeparatorCreditArithmetic.credit (Nat.choose t 2) (Nat.choose s 2) (exactCap m s)

def WindowCertificate (m : Nat) : Prop :=
  ∀ s t a b : Nat,4*m+6≤s → s<265 → t<30 →
    (s+3)/4+9≤a → (s+3)/4+9≤b → a<s → b<s → a+b=s+t →
    exactCap m a+exactCap m b≤ceiling m s+max (credit m t a) (credit m t b)

private theorem paid {N m : Nat} (G : Graph N) {core side : List (Fin N)}
    (once : side.Nodup) (inside : core.Sublist side)
    (bound : G.edgeCountIn side≤exactCap m side.length) :
    G.edgeCountIn side+credit m core.length side.length≤exactCap m side.length+G.edgeCountIn core := by
  unfold credit
  have smaller := EdgeDeficitBudget.edges_partition G core (List.Nodup.sublist inside once)
  have larger := EdgeDeficitBudget.edges_partition G side once
  have retained := EdgeDeficitBudget.sublist_edges (EdgeDeficitBudget.missing G) inside
  exact SeparatorCreditArithmetic.lift_credit bound (by omega)

theorem connected_core {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (late : 4*m+6≤K.vertices.length) (top : K.vertices.length<265)
    (cert : WindowCertificate m) :
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<30 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  have bound (xs : List (Fin (8*m+1))) (distinct : xs.Nodup) (proper : xs.length<s) :
      G.edgeCountIn xs≤exactCap m xs.length := by
    by_cases small : xs.length≤4*m
    · rw [exactCap,ite_eq_left small]
      exact AdaptiveCutCaps.actual_small_cap (by omega : 2≤m) colour sym c absence xs distinct small
    rw [exactCap,ite_eq_right small]
    exact K.proper xs distinct proper
  have degree (x : Fin (8*m+1)) (inCore : x∈K.vertices) :
      (s+3)/4+8≤G.degreeIn K.vertices x := by
    have floor := K.minimum (by omega) x inCore
    have excess : surplus m K.vertices.length=8 := by
      unfold surplus
      split_ifs <;> omega
    simpa only [excess] using floor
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
  have aBound := bound (A++S) (List.nodup_append.mp full).1 aSmall
  have bBound := bound (S++B) (List.nodup_append.mp reassoc).2.1 bSmall
  have glued := SeparatorCreditActual.glued_two G A S B separated
  rw [G.edgeCountIn_perm cover] at glued
  have expected := cert s S.length (A++S).length (S++B).length late top few
    (by simpa only [List.length_append] using sideA)
    (by rw [List.length_append];omega)
    aSmall bSmall (by simp only [List.length_append];omega)
  have payA := paid (m:=m) G (List.nodup_append.mp full).1
    (List.sublist_append_right _ _) aBound
  have payB := paid (m:=m) G (List.nodup_append.mp reassoc).2.1
    (List.sublist_append_left _ _) bBound
  change G.edgeCountIn (A++S)+credit m S.length (A++S).length≤_ at payA
  change G.edgeCountIn (S++B)+credit m S.length (S++B).length≤_ at payB
  have strict := K.above
  change ceiling m s<G.edgeCountIn K.vertices at strict
  rw [Nat.max_def] at expected
  split at expected <;> omega

theorem from_cut_certificate {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (late : 4*m+6≤K.vertices.length) (top : K.vertices.length<265)
    (cert : WindowCertificate m) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c :=
  Odd62PostHeadConnected.from_connected_core lo hi colour sym c absence K (by omega)
    (connected_core lo hi colour sym c absence K late top cert)

#print axioms connected_core
#print axioms from_cut_certificate
end Erdos556External.Odd62PostHeadCuts
