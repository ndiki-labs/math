module
import all Erdos556External.BipartiteShortPaths
import all Erdos556External.BicycleLengthBound

/-! Private necessary supplier for r85 IMPAIRS-BLOC1-RAMPE-ET-NOYAUX.
Christian Hissibini. Every prescribed pair gets actual simple paths of each
admissible parity and length. Endpoints are removed only during recruitment
of a short seed; extensions use the entire original graph. -/
namespace Erdos556External.PrescribedBipartitePaths
open SimpleGraph Erdos556.OddWindows
open TwoPathExtension (degree Outside)
open ActualCoreComponents
open scoped Classical
universe u
set_option autoImplicit false

/-- This includes a vertex which is itself deleted. -/
theorem neighbours_after_deletion {V:Type u} [Fintype V]
    (G:SimpleGraph V) (D:Set V) (x:V):
    degree G.Adj x ≤ Fintype.card {y:↥(Dᶜ) // G.Adj x y.val}+D.ncard := by
  classical
  let old:={y:V // G.Adj x y}
  let remaining:={y:↥(Dᶜ) // G.Adj x y.val}
  let f:old → Sum remaining D := fun y=>
    if h:y.val∈D then .inr ⟨y.val,h⟩ else .inl ⟨⟨y.val,h⟩,y.property⟩
  let value:Sum remaining D → V:=Sum.elim (fun y=>y.val.val) Subtype.val
  have physical (y:old):value (f y)=y.val := by
    dsimp only [f]
    split_ifs <;> rfl
  have injective:Function.Injective f := by
    intro a b equal
    exact Subtype.ext ((physical a).symm.trans ((congrArg value equal).trans (physical b)))
  have bound:=Fintype.card_le_of_injective f injective
  rw [Fintype.card_sum] at bound
  have actual:degree G.Adj x=Fintype.card old:=Fintype.card_congr (Equiv.refl _)
  simpa only [actual,Set.fintypeCard_eq_ncard] using bound

private theorem exists_value_ne {X:Type u} {V:Type u} [Fintype X]
    (f:X → V) (injective:Function.Injective f) (many:2 ≤ Fintype.card X) (a:V):
    ∃x:X,f x≠a := by
  classical
  by_contra absent
  have all:∀x:X,f x=a:=by intro x;by_contra h;exact absent ⟨x,h⟩
  have collapsed:Function.Injective (fun _x:X=>(Unit.unit:Unit)) := by
    intro x y _
    exact injective ((all x).trans (all y).symm)
  have bound:=Fintype.card_le_of_injective (fun _x:X=>(Unit.unit:Unit)) collapsed
  simp only [Fintype.card_unit] at bound
  omega

theorem short_seed {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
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
    have lost:=neighbours_after_deletion G D x
    have old:=minimum x
    simp only [X,TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  have manyY:2 ≤ Fintype.card Y := by
    have lost:=neighbours_after_deletion G D y
    have old:=minimum y
    simp only [Y,TwoPathExtension.degree,←Nat.card_eq_fintype_card] at old lost ⊢
    omega
  obtain ⟨a⟩:Nonempty X:=Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b,unequal⟩:=exists_value_ne (fun b:Y=>b.val.val)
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

theorem extend_two {V:Type u} [Fintype V] {δ p target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (part:V → Bool) (proper:∀a b,G.Adj a b → part a≠part b)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (short:p < target)
    (room:target < Fintype.card V) (degreeRoom:target+3 < 2*δ):
    ∃R:Path G.Adj (p+2+1),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨p+2,by omega⟩=P.vertex ⟨p,by omega⟩ := by
  classical
  have extension:PathExtension.Extends P := by
    by_contra absent
    have connected':∀S:Set V,S.ncard < 76 → (G.induce Sᶜ).Connected:=
      fun S small=>connected S (by omega)
    have components:=GraphPathComponents.strong_margin_components_le_two G minimum
      (by omega) connected' P long absent
    rcases BicycleLengthBound.path_length_cases G minimum P absent components with cap|cap <;> omega
  obtain ⟨d,lower,upper,R,first,last⟩:=extension
  have old:=BipartiteShortPaths.path_parity G part proper P
  have new:=BipartiteShortPaths.path_parity G part proper R
  unfold BipartiteLayerTransport.parity at old new
  rw [first,last] at new
  have two:d=2:=by omega
  subst d
  exact ⟨R,first,last⟩

theorem reach {V:Type u} [Fintype V] {δ target p:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (part:V → Bool) (proper:∀a b,G.Adj a b → part a≠part b)
    (room:target < Fintype.card V) (degreeRoom:target+3 < 2*δ)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (short:p ≤ target)
    (parity:p%2=target%2):
    ∃R:Path G.Adj (target+1),
      R.vertex ⟨0,by omega⟩=P.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨target,by omega⟩=P.vertex ⟨p,by omega⟩ := by
  have go:∀gap k:Nat,target-k=gap → ∀Q:Path G.Adj (k+1),
      3 ≤ k → k ≤ target → k%2=target%2 →
      ∃R:Path G.Adj (target+1),
        R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
        R.vertex ⟨target,by omega⟩=Q.vertex ⟨k,by omega⟩ := by
    intro gap
    induction gap using Nat.strongRecOn with
    | ind gap ih =>
      intro k distance Q positive bound sameParity
      by_cases done:k=target
      · subst k
        exact ⟨Q,rfl,rfl⟩
      · have nextBound:k+2 ≤ target:=by omega
        obtain ⟨L,first,last⟩:=extend_two G minimum dense connected part proper Q positive
          (by omega) room degreeRoom
        have decrease:target-(k+2) < gap:=by omega
        obtain ⟨R,starts,ends⟩:=ih (target-(k+2)) decrease (k+2) rfl L
          (by omega) nextBound (by omega)
        exact ⟨R,starts.trans first,ends.trans last⟩
  exact go (target-p) p rfl P long short parity

/-- All lengths in the exact initial-path range, with true prescribed ends. -/
theorem exact_path {V:Type u} [Fintype V] {δ target:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (part:V → Bool) (proper:∀a b,G.Adj a b → part a≠part b)
    (room:target < Fintype.card V) (degreeRoom:target+3 < 2*δ) (long:6 ≤ target)
    (x y:V) (different:x≠y) (parity:BipartiteLayerTransport.parity (part x) (part y) target):
    ∃R:Path G.Adj (target+1),R.vertex ⟨0,by omega⟩=x ∧
      R.vertex ⟨target,by omega⟩=y := by
  obtain ⟨p,lower,upper,P,first,last⟩:=short_seed G minimum dense connected part proper x y different
  have actual:=BipartiteShortPaths.path_parity G part proper P
  unfold BipartiteLayerTransport.parity at actual parity
  rw [first,last] at actual
  have same:p%2=target%2:=actual.trans parity.symm
  obtain ⟨R,starts,ends⟩:=reach G minimum dense connected part proper room degreeRoom
    P lower (by omega) same
  exact ⟨R,starts.trans first,ends.trans last⟩

#check neighbours_after_deletion
#print axioms neighbours_after_deletion
#check short_seed
#print axioms short_seed
#check extend_two
#print axioms extend_two
#check exact_path
#print axioms exact_path
end Erdos556External.PrescribedBipartitePaths
