module
public meta import Lean.PrivateName
import all Erdos556External.HamiltonConnectedClosure
import all Erdos556External.OddAdaptiveBipartitePaths
import all Erdos556External.ShortNativePaths
import all Erdos556External.SeparatorGeometry
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini, private. The small separator components supply a
spanning path on one side and a short prescribed path on the other. -/
namespace Erdos556External.Odd70ClosurePaths

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open HamiltonConnectedOre ActualCoreComponents TwoPathExtension PathExtension
open SeparatorGeometry (ComponentPath)
open scoped Classical BigOperators
set_option autoImplicit false

theorem physical_degree {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    TwoPathExtension.degree G.Adj v=G.degree v := by
  classical
  exact (Fintype.card_congr (Equiv.refl ↑(G.neighborSet v))).trans (G.card_neighborSet_eq_degree v)

theorem spanning {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (size : 2≤Fintype.card V) (positive : 1≤δ) (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (deficit : 2*Gᶜ.edgeSet.ncard<(δ-1)*((Fintype.card V+1)/2))
    (x y : V) (different : x≠y) : Nonempty (ComponentPath G (Fintype.card V-1) x y) := by
  classical
  rw [←coe_edgeFinset,Set.ncard_coe_finset] at deficit
  have minDegree (v : V) : δ≤G.degree v := (minimum v).trans_eq (physical_degree G v)
  let n := Fintype.card V
  let bad := (Finset.univ : Finset V).filter (fun v=>G.degree v+δ≤n)
  let good := (Finset.univ : Finset V) \ bad
  have degreeBad (v : V) (member : v∈bad) : δ-1≤Gᶜ.degree v := by
    have small := (Finset.mem_filter.mp member).2
    rw [G.degree_compl]
    omega
  have weighted : (δ-1)*bad.card≤2*Gᶜ.edgeFinset.card := by
    have sum : (∑ _v ∈ bad,(δ-1))≤∑ v ∈ bad,Gᶜ.degree v := Finset.sum_le_sum degreeBad
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm bad.card] at sum
    exact sum.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)).trans
      Gᶜ.sum_degrees_eq_twice_card_edges.le)
  have fewer : bad.card<(n+1)/2 := by
    by_contra! many
    exact (not_le_of_gt deficit) ((Nat.mul_le_mul_left (δ-1) many).trans weighted)
  have goodCount : n+1≤2*good.card := by
    have counted : good.card=n-bad.card := by
      unfold good n
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    omega
  have goodAdj (v : V) (member : v∈good) : n+1≤G.degree v+δ := by
    have notBad := (Finset.mem_sdiff.mp member).2
    by_contra! low
    exact notBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have ready := HamiltonConnectedClosure.prescribed G size x y different
  obtain ⟨H⟩ := ready (by
    intro J contains absent
    by_cases joined : ∀ u∈good,∀ v,u≠v → J.Adj u v
    · push_neg at absent
      obtain ⟨u,v,ne,miss⟩ := absent
      have outsideU : u∉good := fun member=>miss (joined u member v ne)
      have outsideV : v∉good := fun member=>miss (joined v member u ne.symm).symm
      have stock (w : V) (outside : w∉good) : good.card≤J.degree w := by
        rw [←J.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun a ha=>(J.mem_neighborFinset w a).mpr
          (joined a ha w (fun same=>outside (same ▸ ha))).symm)
      exact ⟨u,v,ne,miss,by have := stock u outsideU;have := stock v outsideV;omega⟩
    push_neg at joined
    obtain ⟨u,member,v,ne,miss⟩ := joined
    have left : G.degree u≤J.degree u := G.degree_le_of_le contains
    have right : δ≤J.degree v := (minDegree v).trans (G.degree_le_of_le contains)
    have floor := goodAdj u member
    exact ⟨u,v,ne,miss,by omega⟩)
  let cast : Fin (Fintype.card V-1+1) → Fin (Fintype.card V) :=
    Fin.cast (by omega)
  let P : Path G.Adj (Fintype.card V-1+1) :=
    ⟨H.vertex∘cast,H.vertex.injective.comp (Fin.cast_injective _),fun i=>H.edge i.val (by have := i.isLt;omega)⟩
  exact ⟨⟨P,H.starts,H.ends⟩⟩

theorem connected_after_pair {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (stock : 2<Fintype.card V) (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (deficit : Gᶜ.edgeSet.ncard<(δ-1)*(δ-1))
    (D : Set V) (few : D.ncard≤2) : (G.induce Dᶜ).Connected := by
  classical
  rw [←coe_edgeFinset,Set.ncard_coe_finset] at deficit
  let H := G.induce Dᶜ
  have order := complement_order D
  have inhabited : Nonempty ↥(Dᶜ) := Fintype.card_pos_iff.mp (by omega)
  refine { preconnected := ?_, nonempty := inhabited }
  intro x y
  by_contra disconnected
  let A := insert x (H.neighborFinset x)
  let B := insert y (H.neighborFinset y)
  have reachA (u : ↥(Dᶜ)) (member : u∈A) : H.Reachable x u := by
    rcases Finset.mem_insert.mp member with rfl | edge
    · exact Reachable.refl _
    exact ((H.mem_neighborFinset x u).mp edge).reachable
  have reachB (v : ↥(Dᶜ)) (member : v∈B) : H.Reachable y v := by
    rcases Finset.mem_insert.mp member with rfl | edge
    · exact Reachable.refl _
    exact ((H.mem_neighborFinset y v).mp edge).reachable
  have apart (u : ↥A) (v : ↥B) : u.val≠v.val := by
    intro same
    exact disconnected ((reachA u.val u.property).trans (same ▸ (reachB v.val v.property).symm))
  have missing (u : ↥A) (v : ↥B) : ¬G.Adj u.val.val v.val.val := by
    intro edge
    have e : H.Adj u.val v.val := edge
    exact disconnected ((reachA u.val u.property).trans (e.reachable.trans (reachB v.val v.property).symm))
  let f : ↥A × ↥B → ↥Gᶜ.edgeFinset := fun (u,v) =>
    ⟨s(u.val.val,v.val.val),SimpleGraph.mem_edgeFinset.mpr
      ⟨fun h=>apart u v (Subtype.ext h),missing u v⟩⟩
  have injective : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨a,b⟩ same
    have pair : s(u.val.val,v.val.val)=s(a.val.val,b.val.val) := congrArg Subtype.val same
    rcases Sym2.eq_iff.mp pair with ⟨left,right⟩ | ⟨swap,_⟩
    · exact Prod.ext (Subtype.ext (Subtype.ext left)) (Subtype.ext (Subtype.ext right))
    exact (apart u b (Subtype.ext swap)).elim
  have count := Fintype.card_le_of_injective f injective
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at count
  have floor (v : ↥(Dᶜ)) : δ-1≤(insert v (H.neighborFinset v)).card := by
    rw [Finset.card_insert_of_notMem (by simp),←Set.ncard_coe_finset, H.coe_neighborFinset]
    change δ-1≤Nat.card ↥(H.neighborSet v)+1
    rw [Nat.card_eq_fintype_card]
    change δ-1≤TwoPathExtension.degree H.Adj v+1
    have old := minimum v.val
    have lost := degree_after_deletion G D v
    change TwoPathExtension.degree G.Adj v.val≤TwoPathExtension.degree H.Adj v+D.ncard at lost
    omega
  exact (not_le_of_gt deficit) ((Nat.mul_le_mul (floor x) (floor y)).trans count)

macro "closureSeedFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.PrescribedBipartitePaths name.getId))

macro "closureAdvanceFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance name.getId))

private theorem short_seed {V:Type} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+20 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard ≤ 2 → (G.induce Sᶜ).Connected)
    (x y:V) (different:x≠y):
    ∃p:Nat,3 ≤ p ∧ p ≤ 10 ∧ ∃P:Path G.Adj (p+1),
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
  obtain ⟨b,unequal⟩:=(closureSeedFact% Erdos556External.PrescribedBipartitePaths.exists_value_ne) (fun b:Y=>b.val.val)
    (by intro s t same;exact Subtype.ext (Subtype.ext same)) manyY a.val.val
  have distinct:a.val≠b.val:=by intro same;exact unequal (congrArg Subtype.val same).symm
  obtain ⟨q,bound,Q,first,last⟩:=ShortNativePaths.between (G.induce Dᶜ)
    minimum' dense' connected' a.val b.val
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

theorem short_window {V : Type} [Fintype V] {δ target : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (density : Fintype.card V+target+10≤4*δ) (stock : target+3≤δ) (lo : 10≤target)
    (connected : ∀ D : Set V,D.ncard≤2 → (G.induce Dᶜ).Connected)
    (x y : V) (different : x≠y) :
    ∃ q, target≤q ∧ q≤target+1 ∧ Nonempty (ComponentPath G q x y) := by
  obtain ⟨p,lower,upper,P,first,last⟩ := short_seed G minimum (by omega) connected x y different
  have go : ∀ d k : Nat,target-k=d → 3≤k → k≤target+1 →
      ∀ Q : Path G.Adj (k+1),Q.vertex ⟨0,by omega⟩=x → Q.vertex ⟨k,by omega⟩=y →
        ∃ q,target≤q ∧ q≤target+1 ∧ Nonempty (ComponentPath G q x y) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k distance start cap Q starts ends
      by_cases reached : target≤k
      · exact ⟨k,reached,cap,⟨⟨Q,starts,ends⟩⟩⟩
      obtain ⟨j,jlo,jhi,R,head,tail⟩ :=
        (closureAdvanceFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
          G minimum (by omega) (by omega) Q start
      exact ih (target-(k+j)) (by omega) (k+j) rfl (by omega) (by omega) R
        (head.trans starts) (tail.trans ends)
  exact go (target-p) p rfl lower (by omega) P first last

#print axioms spanning
#print axioms connected_after_pair
#print axioms short_window
end Erdos556External.Odd70ClosurePaths
