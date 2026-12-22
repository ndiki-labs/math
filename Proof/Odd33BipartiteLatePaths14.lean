module
import all OddBipartiteLatePaths17
import all Odd34TriangleAdvanceWide
import all Odd34TriangleFive10
import all Odd34TriangleSix10
import all Erdos556External.OddAdaptiveBipartitePaths

/-! Adapted from Odd60BipartitePaths. Both seeding and extension consume a surplus of fourteen. Prescribe both ends of a path in the
actual late bipartition. Each extension preserves those endpoints
and the bipartite parity forces the increment to be two. -/
namespace Erdos556External.Odd33BipartiteLatePaths14

open SimpleGraph Erdos556.OddWindows BipartiteLayerTransport TwoPathExtension ActualCoreComponents
set_option autoImplicit false
universe u

private theorem short_seed {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+14 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 24 → (G.induce Sᶜ).Connected)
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
  have alternative : ∃ b : Y,b.val.val≠a.val.val := by
    by_contra! same
    have inj : Function.Injective (fun _ : Y=>(0 : Fin 1)) := by
      intro b c ignored
      exact Subtype.ext (Subtype.ext ((same b).trans (same c).symm))
    have small := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at small
    omega
  obtain ⟨b,unequal⟩ := alternative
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

theorem exact_path {V : Type} [Fintype V] {m δ target : Nat} (G : SimpleGraph V)
    (lower : 33≤m) (upper : m≤33) (order : 4*m+1≤Fintype.card V)
    (stock : 42≤δ)
    (surplus : Fintype.card V+14≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ S : Set V,S.ncard<24 → (G.induce Sᶜ).Connected)
    (part : V→Bool) (proper : ∀ x y,G.Adj x y → part x≠part y)
    (lo : 6≤target) (hi : target≤2*m-1)
    (x y : V) (different : x≠y) (wanted : parity (part x) (part y) target) :
    ∃ R : Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧ R.vertex ⟨target,by omega⟩=y := by
  classical
  have triangleFree (a b c : V) (ab : G.Adj a b) (ac : G.Adj a c) : ¬G.Adj b c := by
    intro bc
    have one := proper _ _ ab
    have two := proper _ _ ac
    have three := proper _ _ bc
    cases ea : part a <;> cases eb : part b <;> cases ec : part c <;>
      simp [ea,eb,ec] at one two three
  obtain ⟨p,pLow,pHigh,P,first,last⟩ :=
    short_seed G minimum surplus connected part proper x y different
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
      obtain ⟨step,positive,two,R,head,tail⟩ := Odd34TriangleAdvanceWide.extend (m := 34) G Odd34TriangleFive10.extend Odd34TriangleSix10.extend (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega) minimum
        (fun D small=>connected D (by change D.ncard<21 at small;omega)) triangleFree Q long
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
  exact go (target-p) p rfl pLow (by omega) P first last

#print axioms exact_path

end Erdos556External.Odd33BipartiteLatePaths14
