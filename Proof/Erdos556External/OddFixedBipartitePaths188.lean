module
import all Erdos556External.OddFixedPathAdvance188
import all Erdos556External.OddFixedBicycle188
import all Erdos556External.VariableInitialRecruitment
import all Erdos556External.VariableInitialPaths

/-! Christian Hissibini, private. Construct the full range of prescribed
paths in the real fixed-ramp bipartition. Connectivity in this branch
comes directly from the bipartition and the minimum degree. -/
namespace Erdos556External.OddFixedBipartitePaths188

open SimpleGraph RamseyC9 Erdos556 Erdos556.OddWindows BipartiteLayerTransport
open VariableInitialPaths ActualCoreComponents TwoPathExtension
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
open scoped Classical
universe u
set_option autoImplicit false

theorem exact_path {V : Type u} [Fintype V] {δ target m : Nat}
    (G : SimpleGraph V) (large : 184≤m) (upper : m≤290)
    (minimum : ∀ v,δ≤degree G.Adj v) (order : 4*m+1≤Fintype.card V)
    (ramp : (Fintype.card V+3)/4+23≤δ)
    (part : V → Bool) (proper : ∀ x y,G.Adj x y → part x≠part y)
    (lo : 6≤target) (hi : target≤2*m-1)
    (x y : V) (different : x≠y) (wanted : parity (part x) (part y) target) :
    ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
  have dense : Fintype.card V+92≤4*δ := by omega
  have connected := BipartiteConnectivity.connected_after_deletion G minimum part proper
    (margin := 76) (by omega) (by omega) (by omega)
  obtain ⟨p,low,high,P,first,last⟩ := ModerateBipartitePaths.short_seed G minimum
    (by omega) connected part proper x y different
  have go : ∀ d k : Nat,target-k=d → 3≤k → k≤target →
      ∀ Q : Path G.Adj (k+1), Q.vertex ⟨0,by omega⟩=x → Q.vertex ⟨k,by omega⟩=y →
        ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k distance long fits Q starts ends
      by_cases atTarget : k=target
      · subst k
        exact ⟨Q,starts,ends⟩
      obtain ⟨step,positive,two,R,head,tail⟩ := OddFixedPathAdvance188.«extends» G minimum large upper
        (by omega) (by omega) (by omega) (by omega)
        (fun S few => connected S (by omega)) Q long
      have beforeParity := BipartiteShortPaths.path_parity G part proper Q
      have afterParity := BipartiteShortPaths.path_parity G part proper R
      rw [starts,ends] at beforeParity
      rw [head,tail,starts,ends] at afterParity
      unfold parity at beforeParity afterParity wanted
      have increment : step=2 := by omega
      subst step
      have below : k+2≤target := by omega
      exact ih (target-(k+2)) (by omega) (k+2) rfl (by omega) below R
        (head.trans starts) (tail.trans ends)
  exact go (target-p) p rfl low (by omega) P first last

theorem for_core {m N : Nat} (large : 184≤m) (upper : m≤290)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (H : VariableHereditaryCore.Core m 22 colour symmetric c)
    (part : {v : Fin N // v∈H.vertices} → Bool)
    (proper : ∀ x y,(coreGraph H).Adj x y → part x≠part y) :
    InitialData (m := m) colour c := by
  classical
  let initial := sides H.vertices part
  refine ⟨initial,?_,sides_distinct H.vertices H.distinct part,sides_apart H.vertices part,?_,?_⟩
  · let δ := (H.vertices.length+3)/4+23
    have minimum : ∀ x,δ≤degree (coreGraph H).Adj x := by
      intro x
      have same : degree (coreGraph H).Adj x=
          degree ((InitialCoreConnectivity.actualGraph (colourGraph colour symmetric c)).induce
            {v | v∈H.vertices}).Adj x := Fintype.card_congr (Equiv.refl _)
      rw [same,family_degree _ H.vertices H.distinct x]
      exact H.minimum x.val x.property
    have order := family_order H.vertices H.distinct
    have orderLower : 4*m+1≤Fintype.card {v : Fin N // v∈H.vertices} := by rw [order];exact H.lower
    have ramp : (Fintype.card {v : Fin N // v∈H.vertices}+3)/4+23≤δ := by rw [order]
    intro i j x hx y hy different target lower roof wanted
    obtain ⟨vx,lx⟩ := (mem_sides H.vertices part i x).mp hx
    obtain ⟨vy,ly⟩ := (mem_sides H.vertices part j y).mp hy
    let xH : {v : Fin N // v∈H.vertices} := ⟨x,vx⟩
    let yH : {v : Fin N // v∈H.vertices} := ⟨y,vy⟩
    have realParity : parity (part xH) (part yH) target := by
      simpa only [xH,yH,lx,ly] using wanted
    obtain ⟨P,first,last⟩ := exact_path (coreGraph H) large upper minimum orderLower ramp
      part proper lower roof xH yH (fun same => different (congrArg Subtype.val same)) realParity
    exact ⟨{
      path := {
        vertex := fun k => (P.vertex k).val
        injective := fun _ _ same => P.injective (Subtype.ext same)
        step := fun k => (P.step k).2 }
      starts := congrArg Subtype.val first
      ends := congrArg Subtype.val last
      inside := fun k => sides_cover H.vertices part (P.vertex k) }⟩
  · intro i x hx y hy different edge
    obtain ⟨vx,lx⟩ := (mem_sides H.vertices part i x).mp hx
    obtain ⟨vy,ly⟩ := (mem_sides H.vertices part i y).mp hy
    have actual : (coreGraph H).Adj ⟨x,vx⟩ ⟨y,vy⟩ := ⟨different,edge⟩
    exact proper _ _ actual (lx.trans ly.symm)
  · change 4*m+1≤(pool (sides H.vertices part)).length
    rw [sides_length]
    exact H.lower

/-- A fixed-ramp core with the required deletion connectivity supplies
the initial bipartite departure under absence of the exact odd cycle. -/
theorem from_connected_core {m : Nat} (large : 184≤m) (upper : m≤290)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : VariableHereditaryCore.Core m 22 colour symmetric c)
    (connected : ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<30 →
      ((coreGraph K).induce Dᶜ).Connected) :
    InitialData (m:=m) colour c := by
  classical
  let G := coreGraph K
  let delta := (K.vertices.length+3)/4+23
  have minimum : ∀ v,delta≤TwoPathExtension.degree G.Adj v := by
    intro v
    have same : TwoPathExtension.degree G.Adj v = TwoPathExtension.degree
        ((InitialCoreConnectivity.actualGraph (colourGraph colour symmetric c)).induce
          {x | x∈K.vertices}).Adj v := Fintype.card_congr (Equiv.refl _)
    rw [same,ActualCoreComponents.family_degree _ K.vertices K.distinct v]
    exact K.minimum v.val v.property
  have exactOrder := ActualCoreComponents.family_order K.vertices K.distinct
  have order : 4*m+1≤Fintype.card {v : Fin (8*m+1) // v∈K.vertices} := by
    rw [exactOrder]
    exact K.lower
  have ramp : (Fintype.card {v : Fin (8*m+1) // v∈K.vertices}+3)/4+23≤delta := by
    rw [exactOrder]
  rcases OddFixedBicycle188.cycle_or_bipartite G large upper minimum order ramp connected with
    ⟨part,proper⟩ | cycle
  · exact for_core large upper colour symmetric c K part proper
  exact False.elim (absence (VariableInitialRecruitment.cycle_to_colouring colour symmetric c K cycle))

#print axioms from_connected_core
#print axioms exact_path
#print axioms for_core

end Erdos556External.OddFixedBipartitePaths188
