module
import all Odd62LateConnected
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.SeparatorCreditActual

/-! Exact hereditary caps below the ramp suffice to rule out a late
separator without spending any credit on its shared edges. -/
namespace Erdos556External.Odd62LateCuts

open SimpleGraph Erdos556 RamseyC9 Odd62Ramp
set_option autoImplicit false

def exactCap (m s : Nat) : Nat :=
  if s≤4*m then AdaptiveCutCaps.cap m 13 s else ceiling m s

def CutCertificate (m : Nat) : Prop :=
  ∀ s a b : Nat,265≤s → s≤8*m+1 →
    (s+3)/4+9≤a → (s+3)/4+9≤b → a<s → b<s → a+b≤s+29 →
    exactCap m a+exactCap m b≤ceiling m s

theorem connected_core {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (late : 265≤K.vertices.length)
    (cert : CutCertificate m) :
    ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<30 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected := by
  classical
  let G := colourGraph colour sym c
  let s := K.vertices.length
  have size : s≤8*m+1 := by
    have placed := K.distinct.length_le_of_subset
      (show K.vertices⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [s,List.length_finRange] using placed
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
  have expected := cert s (A++S).length (S++B).length late size
    (by simpa only [List.length_append] using sideA)
    (by rw [List.length_append];omega)
    aSmall bSmall (by simp only [List.length_append];omega)
  have strict := K.above
  change ceiling m s<G.edgeCountIn K.vertices at strict
  omega

theorem from_cut_certificate {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (late : 265≤K.vertices.length)
    (cert : CutCertificate m) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c :=
  Odd62LateConnected.from_connected_core lo hi colour sym c absence K late
    (connected_core lo hi colour sym c absence K late cert)

#print axioms connected_core
#print axioms from_cut_certificate
end Erdos556External.Odd62LateCuts
