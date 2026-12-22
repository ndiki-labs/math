module
import all Erdos556External.AdaptiveCutCaps
import all Erdos556External.InitialCoreConnectivity
import all Erdos556External.SeparatorCreditActual

/-! Christian Hissibini, private. Variable hereditary ramp for 70≤m ≤ 82.
The graph argument consumes the integer bounds for genuinely separated
parts and credits the shared cut from the better of its two unions. -/
namespace Erdos556External.Odd70Cuts

open SimpleGraph RamseyC9
set_option autoImplicit false

def headSurplus (_ : Nat) : Nat := 14

theorem headSurplus_bounds (m : Nat) : 14≤headSurplus m ∧ headSurplus m≤14 := by simp [headSurplus]

def middle (m : Nat) : Nat := 4*m+(if m=70 then 17 else 13)

def terminal (m : Nat) : Nat := 4*m+141

def excess (m s : Nat) : Nat :=
  if s<middle m then headSurplus m
  else if s<middle m+4 then 13
  else if s<middle m+8 then 12
  else if s<middle m+12 then 11
  else if s<middle m+16 then 10
  else if s<terminal m then 9
  else 8

def links (m s : Nat) : Nat :=
  if s<middle m then 30 else if s<terminal m then 38 else 46

theorem middle_bounds (m : Nat) : 4*m+13≤middle m ∧ middle m≤4*m+17 := by
  unfold middle
  split <;> omega

def degree (m s : Nat) : Nat := (s+3)/4+excess m s

def cap (m : Nat) : Nat → Nat
  | 0 => AdaptiveCutCaps.cap m 13 0
  | p+1 =>
    if p+1≤4*m then AdaptiveCutCaps.cap m 13 (p+1)
    else cap m p+(degree m (p+1)-1)

theorem cap_small {m s : Nat} (small : s≤4*m) :
    cap m s=AdaptiveCutCaps.cap m 13 s := by
  cases s with
  | zero => rfl
  | succ p => exact ite_eq_left small

theorem cap_step {m p : Nat} (late : 4*m<p+1) :
    cap m (p+1)=cap m p+(degree m (p+1)-1) :=
  ite_eq_right (Nat.not_le.mpr late)

def separatorCredit (m t a : Nat) : Nat :=
  SeparatorCreditActual.sizeCredit m a t (cap m a)

def CutCertificate (m : Nat) : Prop :=
  ∀ s t a b : Nat, middle m≤s → s≤8*m+1 → t<links m s →
    degree m s+1≤a → degree m s+1≤b → a<s → b<s → a+b=s+t →
    cap m a+cap m b≤cap m s+max (separatorCredit m t a) (separatorCredit m t b)

structure Core {m : Nat} (G : Graph (8*m+1)) where
  vertices : List (Fin (8*m+1))
  distinct : vertices.Nodup
  lower : 4*m<vertices.length
  upper : vertices.length≤8*m+1
  above : cap m vertices.length<G.edgeCountIn vertices
  proper : ∀ xs : List (Fin (8*m+1)), xs.Nodup → xs.length<vertices.length →
    G.edgeCountIn xs≤cap m xs.length
  minimum : ∀ x∈vertices, degree m vertices.length≤G.degreeIn vertices x

theorem recruit {m : Nat} (large : 70≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬ Erdos556.MonochromaticCycle (2*m+1) colour)
    (global : cap m (8*m+1)<(colourGraph colour sym c).edgeCount) :
    Nonempty (Core (colourGraph colour sym c)) := by
  classical
  let G := colourGraph colour sym c
  let admits (s : Nat) := ∃ xs : List (Fin (8*m+1)), xs.Nodup ∧
    xs.length=s ∧ cap m s<G.edgeCountIn xs
  have possible : ∃ s,admits s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact global
  let s := Nat.find possible
  obtain ⟨xs,once,size,above⟩ := Nat.find_spec possible
  change xs.length=s at size
  change cap m s<G.edgeCountIn xs at above
  have proper (ys : List (Fin (8*m+1))) (distinct : ys.Nodup) (shorter : ys.length<s) :
      G.edgeCountIn ys≤cap m ys.length := by
    by_contra! exceeds
    exact Nat.find_min possible shorter ⟨ys,distinct,rfl,exceeds⟩
  have lower : 4*m<s := by
    by_contra! small
    have head : G.edgeCountIn xs≤AdaptiveCutCaps.cap m 13 xs.length :=
      AdaptiveCutCaps.actual_small_cap (by omega : 2≤m) colour sym c absence xs once (by omega)
    rw [size,←cap_small small] at head
    exact (not_lt_of_ge head) above
  have upper : s≤8*m+1 := by
    have hosted := once.length_le_of_subset
      (show xs⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using hosted
  have floor (x : Fin (8*m+1)) (member : x∈xs) : degree m s≤G.degreeIn xs x := by
    have predecessor : (xs.erase x).length+1=s := by
      rw [List.length_erase_of_mem member,size]
      have positive := List.length_pos_of_mem member
      omega
    have prior := proper (xs.erase x) (once.erase x) (by omega)
    have step := cap_step (m := m) (p := (xs.erase x).length) (by omega)
    rw [predecessor] at step
    have deletion := G.edgeCountIn_erase member
    omega
  exact ⟨⟨xs,once,by rwa [size],by rwa [size],by rwa [size],by simpa only [size] using proper,
    by simpa only [size] using floor⟩⟩

private theorem paid_bound {m N : Nat} (G : Graph N) (host A S B : List (Fin N))
    (cover : (A++S++B).Perm host) (distinct : host.Nodup)
    (separated : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    (aBound : G.edgeCountIn (A++S)≤cap m (A++S).length)
    (bBound : G.edgeCountIn (S++B)≤cap m (S++B).length) :
    G.edgeCountIn host+max (separatorCredit m S.length (A++S).length) (separatorCredit m S.length (S++B).length)≤
      cap m (A++S).length+cap m (S++B).length := by
  have full := cover.nodup_iff.mpr distinct
  have reassoc : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using full
  have aOnce := (List.nodup_append.mp full).1
  have bOnce := (List.nodup_append.mp reassoc).2.1
  have glued := SeparatorCreditActual.glued_two G A S B separated
  rw [G.edgeCountIn_perm cover] at glued
  have one := SeparatorCreditActual.paid_side (m := m) G aOnce (List.sublist_append_right _ _) aBound
  have two := SeparatorCreditActual.paid_side (m := m) G bOnce (List.sublist_append_left _ _) bBound
  change G.edgeCountIn (A++S)+separatorCredit m S.length (A++S).length≤_ at one
  change G.edgeCountIn (S++B)+separatorCredit m S.length (S++B).length≤_ at two
  omega

theorem connected_late {m : Nat} (large : 70≤m) {G : Graph (8*m+1)} (K : Core G)
    (late : middle m≤K.vertices.length) (checked : CutCertificate m) :
    ∀ D : Set {v // v∈K.vertices},D.ncard<links m K.vertices.length →
      (((InitialCoreConnectivity.actualGraph G).induce {v | v∈K.vertices}).induce Dᶜ).Connected := by
  classical
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
    (InitialCoreConnectivity.actualGraph G) K.vertices K.distinct
    (by have stock := K.lower; unfold links; split_ifs <;> omega)
  intro S A B few cover first last separated
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A first
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil B last
  have dx := K.minimum x (cover.subset (List.mem_append_left B (List.mem_append_left S hx)))
  have dy := K.minimum y (cover.subset (List.mem_append_right (A++S) hy))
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
  have aSmall : (A++S).length<K.vertices.length := by rw [List.length_append];omega
  have bSmall : (S++B).length<K.vertices.length := by rw [List.length_append];omega
  have full := cover.nodup_iff.mpr K.distinct
  have reassoc : (A++(S++B)).Nodup := by simpa only [List.append_assoc] using full
  have aBound := K.proper (A++S) (List.nodup_append.mp full).1 aSmall
  have bBound := K.proper (S++B) (List.nodup_append.mp reassoc).2.1 bSmall
  have actual := paid_bound G K.vertices A S B cover K.distinct separated aBound bBound
  have expected := checked K.vertices.length S.length (A++S).length (S++B).length
    late K.upper few (by simpa only [List.length_append] using sideA)
    (by simpa only [List.length_append,Nat.add_comm] using sideB)
    aSmall bSmall (by simp only [List.length_append];omega)
  have strict := K.above
  omega

#print axioms recruit
#print axioms connected_late

end Erdos556External.Odd70Cuts
