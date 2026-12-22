module
public meta import Lean.PrivateName
import all Erdos556External.OddAdaptiveBicycle
import all Erdos556External.VariableInitialRecruitment
import all Erdos556External.VariableInitialPaths
import Lean

/-! Christian Hissibini, private. Construct the full range of prescribed
paths in the real adapted-ramp bipartition. Connectivity in this branch
comes directly from the bipartition and the minimum degree. -/
namespace Erdos556External.OddAdaptiveBipartitePaths

open SimpleGraph RamseyC9 Erdos556 Erdos556.OddWindows BipartiteLayerTransport
open VariableInitialPaths ActualCoreComponents TwoPathExtension
open scoped Classical
universe u
open ActualInitialPaths (sides mem_sides sides_distinct sides_apart sides_cover sides_length)
set_option autoImplicit false

macro "adaptiveSeedFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.PrescribedBipartitePaths name.getId))

private theorem short_seed {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+20 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 25 → (G.induce Sᶜ).Connected)
    (part:V → Bool) (proper:∀a b,G.Adj a b → part a≠part b)
    (x y:V) (different:x≠y):
    ∃p:Nat,3 ≤ p ∧ p ≤ 6 ∧ ∃P:Path G.Adj (p+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨p,by omega⟩=y := by
  classical
  let D:Set V:={x,y}
  have count:D.ncard=2:=Set.ncard_pair different
  have minimum':∀z:↥(Dᶜ),δ-2 ≤ degree (G.induce Dᶜ).Adj z := by
    intro z
    have old:=minimum z.val
    have lost:=degree_after_deletion G D z
    simp only [TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  have order:=complement_order D
  have dense':Fintype.card ↥(Dᶜ) < 4*(δ-2) := by
    simp only [←Nat.card_eq_fintype_card] at order dense ⊢
    omega
  have connected':(G.induce Dᶜ).Connected:=connected D (by omega)
  let X:={a:↥(Dᶜ) // G.Adj x a.val}
  let Y:={b:↥(Dᶜ) // G.Adj y b.val}
  have manyX:2 ≤ Fintype.card X := by
    have lost:=PrescribedBipartitePaths.neighbours_after_deletion G D x
    have old:=minimum x
    simp only [X,TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  have manyY:2 ≤ Fintype.card Y := by
    have lost:=PrescribedBipartitePaths.neighbours_after_deletion G D y
    have old:=minimum y
    simp only [Y,TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  obtain ⟨a⟩:Nonempty X:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b,unequal⟩:=(adaptiveSeedFact% Erdos556External.PrescribedBipartitePaths.exists_value_ne) (fun b:Y=>b.val.val)
    (by intro s t same;exact Subtype.ext (Subtype.ext same)) manyY a.val.val
  have distinct:a.val≠b.val:=by intro same;exact unequal (congrArg Subtype.val same).symm
  obtain ⟨q,bound,Q,first,last⟩:=BipartiteShortPaths.between (G.induce Dᶜ)
    minimum' dense' (fun z=>part z.val) (by intro s t edge;exact proper _ _ edge)
    connected' a.val b.val
  have positive:1 ≤ q := by
    by_contra absent
    have index:(⟨0,by omega⟩:Fin (q+1))=⟨q,by omega⟩:=Fin.ext (by omega)
    exact distinct (first.symm.trans ((congrArg Q.vertex index).trans last))
  let pool:List V:=(Finset.univ:Finset ↥(Dᶜ)).toList.map Subtype.val
  have outside:∀z∈pool,z∉D := by
    intro z member
    obtain ⟨w,_,same⟩:=List.mem_map.mp member
    exact same ▸ w.property
  let route:LayerRoutes.Route G.Adj pool q a.val.val b.val.val :=
    { path:=
        { vertex:=fun i=>(Q.vertex i).val
          injective:=by intro i j same;exact Q.injective (Subtype.ext same)
          step:=by intro i;exact Q.step i }
      starts:=congrArg Subtype.val first
      ends:=congrArg Subtype.val last
      inside:=by intro i;exact List.mem_map.mpr ⟨Q.vertex i,by simp,rfl⟩ }
  have xFresh:x∉pool:=fun h=>outside x h (by simp [D])
  have yFresh:y∉x::pool := by
    intro member
    rcases List.mem_cons.mp member with same|old
    · exact different same.symm
    · exact outside y old (by simp [D])
  let framed:=(route.prepend x xFresh a.property).append y yFresh b.property.symm
  exact ⟨q+1+1,by omega,by omega,framed.path,framed.starts,framed.ends⟩

theorem exact_path {V : Type u} [Fintype V] {δ target m b : Nat}
    (G : SimpleGraph V) (large : 87≤m) (offset : 11≤b) (upper : m≤8*b+7)
    (minimum : ∀ v,δ≤degree G.Adj v) (order : 4*m+1≤Fintype.card V)
    (ramp : (Fintype.card V+3)/4+b≤δ)
    (part : V → Bool) (proper : ∀ x y,G.Adj x y → part x≠part y)
    (lo : 6≤target) (hi : target≤2*m-1)
    (x y : V) (different : x≠y) (wanted : parity (part x) (part y) target) :
    ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
  have dense : Fintype.card V+4*b≤4*δ := by omega
  have connected := BipartiteConnectivity.connected_after_deletion G minimum part proper
    (margin := 25) (by omega) (by omega) (by omega)
  obtain ⟨p,low,high,P,first,last⟩ := short_seed G minimum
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
      obtain ⟨step,positive,two,R,head,tail⟩ := OddAdaptivePathAdvance.«extends» G minimum large offset upper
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

theorem for_core {m N b : Nat} (large : 87≤m) (offset : 11≤b) (upper : m≤8*b+7)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (H : VariableHereditaryCore.Core m (b-1) colour symmetric c)
    (part : {v : Fin N // v∈H.vertices} → Bool)
    (proper : ∀ x y,(coreGraph H).Adj x y → part x≠part y) :
    InitialData (m := m) colour c := by
  classical
  let initial := sides H.vertices part
  refine ⟨initial,?_,sides_distinct H.vertices H.distinct part,sides_apart H.vertices part,?_,?_⟩
  · let δ := (H.vertices.length+3)/4+b
    have minimum : ∀ x,δ≤degree (coreGraph H).Adj x := by
      intro x
      have same : degree (coreGraph H).Adj x=
          degree ((InitialCoreConnectivity.actualGraph (colourGraph colour symmetric c)).induce
            {v | v∈H.vertices}).Adj x := Fintype.card_congr (Equiv.refl _)
      rw [same,family_degree _ H.vertices H.distinct x]
      simpa only [show b-1+1=b by omega] using H.minimum x.val x.property
    have order := family_order H.vertices H.distinct
    have orderLower : 4*m+1≤Fintype.card {v : Fin N // v∈H.vertices} := by rw [order];exact H.lower
    have ramp : (Fintype.card {v : Fin N // v∈H.vertices}+3)/4+b≤δ := by rw [order]
    intro i j x hx y hy different target lower roof wanted
    obtain ⟨vx,lx⟩ := (mem_sides H.vertices part i x).mp hx
    obtain ⟨vy,ly⟩ := (mem_sides H.vertices part j y).mp hy
    let xH : {v : Fin N // v∈H.vertices} := ⟨x,vx⟩
    let yH : {v : Fin N // v∈H.vertices} := ⟨y,vy⟩
    have realParity : parity (part xH) (part yH) target := by
      simpa only [xH,yH,lx,ly] using wanted
    obtain ⟨P,first,last⟩ := exact_path (coreGraph H) large offset upper minimum orderLower ramp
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

#print axioms exact_path
#print axioms for_core

/-- Produce the actual bipartite departure once all deletions below order
thirty are connected. The forbidden cycle is used on the original colouring. -/
theorem from_connected_core {m N b : Nat} (large : 87≤m) (offset : 11≤b) (upper : m≤8*b+7)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (H : VariableHereditaryCore.Core m (b-1) colour symmetric c)
    (connected : ∀ D : Set {v : Fin N // v∈H.vertices},D.ncard<30 →
       ((coreGraph H).induce Dᶜ).Connected) :
    InitialData (m := m) colour c := by
  classical
  let V := {v : Fin N // v∈H.vertices}
  let G := coreGraph H
  let δ := (H.vertices.length+3)/4+b
  have order : Fintype.card V=H.vertices.length := family_order H.vertices H.distinct
  have minimum (x : V) : δ≤degree G.Adj x := by
    have same : degree G.Adj x=
        degree ((InitialCoreConnectivity.actualGraph (colourGraph colour symmetric c)).induce
          {v | v∈H.vertices}).Adj x := Fintype.card_congr (Equiv.refl _)
    rw [same,family_degree _ H.vertices H.distinct x]
    simpa only [δ,show b-1+1=b by omega] using H.minimum x.val x.property
  have orderLower : 4*m+1≤Fintype.card V := order.symm ▸ H.lower
  have ramp : (Fintype.card V+3)/4+b≤δ := by rw [order]
  rcases OddAdaptiveBicycle.cycle_or_bipartite G large offset upper minimum orderLower ramp connected with
    ⟨part,proper⟩ | cycle
  · exact for_core large offset upper colour symmetric c H part proper
  exact False.elim (absence (VariableInitialRecruitment.cycle_to_colouring colour symmetric c H cycle))

#print axioms from_connected_core

end Erdos556External.OddAdaptiveBipartitePaths
