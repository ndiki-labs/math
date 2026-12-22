module
import all Erdos556External.EvenVariableConnectivity291
import all Erdos556External.FlexibleBicycleCycles
import all Erdos556External.ModerateBipartitePaths

/-! Private selected universal lower-even colouring root, Christian Hissibini.
The flexible structural consumer accepts the exact EVEN target. All
actual cores, cuts, bipartitions, prescribed paths and cycles are recruited.
DRAFT until all-new-body independent replay, exact types, axioms and the
unchanged private admission path pass. No full-master closure from this file. -/
namespace Erdos556External.EvenVariableCycle291
open SimpleGraph Erdos556 Erdos556.OddWindows ActualOddBase ActualCoreComponents
open TwoPathExtension (degree)
open scoped Classical
universe u
set_option autoImplicit false

private theorem bipartite_cycle {V : Type u} [Fintype V] {m δ : Nat}
    (G : SimpleGraph V) (large : 291≤m) (minimum : ∀v,δ≤degree G.Adj v)
    (dense : Fintype.card V+80≤4*δ) (degreeFloor : 324≤δ)
    (orderLower : 4*m+1≤Fintype.card V) (degreeRoom : 2*m+2<2*δ)
    (part : V → Bool) (proper : ∀x y,G.Adj x y → part x≠part y) :
    (labelled G).HasCycleLength (2*m) := by
  classical
  obtain ⟨x⟩ : Nonempty V:=Fintype.card_pos_iff.mp (by omega)
  have positive : 0<degree G.Adj x:=lt_of_lt_of_le (by omega : 0<δ) (minimum x)
  obtain ⟨y⟩ : Nonempty {v : V // G.Adj x v}:=Fintype.card_pos_iff.mp positive
  let p:=2*m-1
  have parity : BipartiteLayerTransport.parity (part x) (part y.val) p := by
    unfold BipartiteLayerTransport.parity
    rw [if_neg (proper _ _ y.property)]
    dsimp [p]
    omega
  obtain ⟨P,first,last⟩:=ModerateBipartitePaths.exact_path_without_connectivity (target:=p)
    G minimum (by omega) degreeFloor (by omega) part proper
    (by dsimp [p];omega) (by dsimp [p];omega) (by dsimp [p];omega)
    x y.val y.property.ne parity
  let e:=Fintype.equivFin V
  let S:=BicycleCyclePair.labelledPath G P
  have close : (labelled G).Adj (S.vertex ⟨p,by omega⟩) (S.vertex ⟨0,by omega⟩) := by
    change G.Adj (e.symm (e (P.vertex ⟨p,by omega⟩)))
      (e.symm (e (P.vertex ⟨0,by omega⟩)))
    simpa only [Equiv.symm_apply_apply,first,last] using y.property.symm
  have cycle : (labelled G).HasCycleLength (p+1):=
    ⟨S.vertex,S.injective,(labelled G).cycle_embedding_of_closed_path S close⟩
  simpa only [p,show 2*m-1+1=2*m by omega] using cycle

theorem ramsey_m {m : Nat} (tail : 291≤m) : RamseyProperty (2*m) (8*m-3) := by
  classical
  intro colour symmetric
  by_contra cycleFree
  obtain ⟨blue,H,connected⟩:=EvenVariableConnectivity291.recruit tail colour symmetric cycleFree
  let V:=↥({v : Fin (8*m-3) | v∈H.vertices})
  let G : SimpleGraph V:=(InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
    {v|v∈H.vertices}
  let M:=max 291 (m-2)
  let b:=EvenVariableCore291.offset m+1
  let δ:=(H.vertices.length+3)/4+b
  have minimum : ∀v : V,δ≤degree G.Adj v := by
    intro v
    change δ≤degree ((InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
      {v|v∈H.vertices}).Adj v
    rw [family_degree (RamseyC9.colourGraph colour symmetric blue) H.vertices H.distinct v]
    exact H.minimum v.val v.property
  have sameOrder : Fintype.card V=Fintype.card {v : Fin (8*m-3) // v∈H.vertices}:=
    Fintype.card_congr (Equiv.refl _)
  have order : Fintype.card V=H.vertices.length:=sameOrder.trans (family_order H.vertices H.distinct)
  have orderLower : 4*m+1≤Fintype.card V := by rw [order];exact H.lower
  have bLong : 48≤b := by dsimp [b,EvenVariableCore291.offset];omega
  have degreeLower : m+b+1≤δ := by have lower:=H.lower;dsimp [δ];omega
  have dense : Fintype.card V+80≤4*δ := by rw [order];dsimp [δ];omega
  have Mlarge : 291≤M := by dsimp [M];omega
  have Msmall : M≤m := by dsimp [M];omega
  have cap : M≤12*b := by
    have bound : m≤6*b+7 := by dsimp [b,EvenVariableCore291.offset];omega
    omega
  have orderLowerM : 4*M+1≤Fintype.card V := by omega
  have ramp : (Fintype.card V+3)/4+b≤δ := by rw [order]
  have targetUpper : 2*m≤2*M+4 := by dsimp [M];omega
  have cycle : (labelled G).HasCycleLength (2*m) := by
    rcases FlexibleBicycleCycles.cycle_or_bipartite (m:=M) (target:=2*m) G minimum Mlarge orderLowerM ramp bLong cap connected (by omega) targetUpper with proper|cycle
    · obtain ⟨part,valid⟩:=proper
      exact bipartite_cycle G tail minimum dense (by omega) orderLower (by omega) part valid
    · exact cycle
  obtain ⟨vertices,injective,rim⟩:=cycle
  let actual : Fin (2*m) → Fin (8*m-3):=fun i=>((Fintype.equivFin V).symm (vertices i)).val
  apply cycleFree
  refine ⟨actual,?_,blue,?_⟩
  · intro i j same
    apply injective
    apply (Fintype.equivFin V).symm.injective
    exact Subtype.ext same
  · intro i
    exact (rim i).2

theorem annexA_all_even_from582 (n : Nat) (lower : 582≤n) (even : n%2=0) :
    AnnexA n (4*n-3) := by
  let m:=n/2
  have same : n=2*m := by dsimp [m];omega
  have lowerM : 291≤m := by dsimp [m];omega
  have order : 4*n-3=8*m-3 := by omega
  have conclusion : AnnexA (2*m) (8*m-3):=
    (annexA_iff_ramseyProperty (by omega : 2≤2*m)).mpr (ramsey_m lowerM)
  simpa only [←same,←order] using conclusion

/-- Explicit comparison with the mathematical colouring Ramsey formulation. -/
theorem ramseyProperty_all_even_from582 (n : Nat) (lower : 582≤n) (even : n%2=0) :
    RamseyProperty n (4*n-3) :=
  (annexA_iff_ramseyProperty (by omega)).mp (annexA_all_even_from582 n lower even)

#print axioms ramsey_m
#print axioms annexA_all_even_from582
#print axioms ramseyProperty_all_even_from582
end Erdos556External.EvenVariableCycle291
