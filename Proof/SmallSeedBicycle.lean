module
import all Even18SeedBicycle
import all Erdos556External.CoupledPathComponents
import all Erdos556External.RoutePathTransport

/-! Christian Hissibini, private. Pack paths between two closed neighbourhoods.
Large distance forces many disjoint interior vertices in addition to the
neighbourhoods themselves. -/
namespace Erdos556External.SmallSeedBicycle
open SimpleGraph Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents ModerateOddSeed
open TwoPathExtension (Outside degree outsideContacts)
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem distance_bound {V : Type u} [Fintype V] {δ k t : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ ≤ degree G.Adj v)
    (network : ∀ S : Set V,S.ncard<k → (G.induce Sᶜ).Connected)
    (fit : k≤δ+1) (low : 2≤t) (dense : Fintype.card V<2*(δ+1)+k*(t-2))
    {x y : V} (w : G.Walk x y) (optimal : ∀ r : G.Walk x y,w.length≤r.length) :
    w.length≤t := by
  classical
  by_contra! long
  let N (v : V) := Finset.univ.filter (fun z=>G.Adj v z)
  let ball (v : V) := insert v (N v)
  have volume (v : V) : δ+1≤(ball v).card := by
    have eq : Fintype.card {z : V // G.Adj v z}=(N v).card :=
      Fintype.card_of_subtype (N v) (by intro z;simp [N])
    have size : degree G.Adj v=(N v).card := by
      exact (Fintype.card_congr (Equiv.refl {z : V // G.Adj v z})).trans eq
    have fresh : v∉N v := by simp [N]
    dsimp only [ball]
    rw [Finset.card_insert_of_notMem fresh,←size]
    exact Nat.add_le_add_right (minimum v) _
  have near (v z : V) (mem : z∈ball v) : ∃ r : G.Walk v z,r.length≤1 := by
    rcases Finset.mem_insert.mp mem with same|inside
    · subst z
      exact ⟨.nil,by simp⟩
    exact ⟨.cons (Finset.mem_filter.mp inside).2 .nil,by simp⟩
  have disjoint : Disjoint (ball x) (ball y) := by
    rw [Finset.disjoint_left]
    intro z left right
    obtain ⟨a,first⟩ := near x z left
    obtain ⟨b,last⟩ := near y z right
    have h := optimal (a.append b.reverse)
    rw [Walk.length_append,Walk.length_reverse] at h
    omega
  obtain ⟨a,b,paths,_,_,valid,separate⟩ :=
    TwoTerminalRoutes.recruit G k network (ball x) (ball y)
      (fit.trans (volume x)) (fit.trans (volume y))
  have lengths (i : Fin k) : t-1≤(paths i).length := by
    obtain ⟨A,first⟩ := near x (a i) (valid i).1
    obtain ⟨B,last⟩ := near y (b i) (valid i).2.1
    have h := optimal (A.append ((paths i).append B.reverse))
    rw [Walk.length_append,Walk.length_append,Walk.length_reverse] at h
    omega
  let rest := (ball x∪ball y)ᶜ
  let middle (i : Fin k) (j : Fin (t-2)) := (paths i).getVert (j.val+1)
  have belongs (i : Fin k) (j : Fin (t-2)) : middle i j∈rest := by
    have inside : middle i j∈(paths i).support := (paths i).getVert_mem_support _
    have index : j.val+1<(paths i).length := by
      have := lengths i
      have := j.isLt
      omega
    rw [Finset.mem_compl,Finset.mem_union]
    rintro (left|right)
    · have same := (valid i).2.2.2.1 _ inside left
      have eq := (valid i).2.2.1.getVert_injOn
        (show j.val+1≤(paths i).length by omega) (show 0≤(paths i).length by omega)
        (same.trans (paths i).getVert_zero.symm)
      omega
    have same := (valid i).2.2.2.2 _ inside right
    have eq := (valid i).2.2.1.getVert_injOn
      (show j.val+1≤(paths i).length by omega)
      (show (paths i).length≤(paths i).length from Nat.le_refl _)
      (same.trans (paths i).getVert_length.symm)
    omega
  let take : Fin k × Fin (t-2) → ↥rest :=
    fun z=>⟨middle z.1 z.2,belongs z.1 z.2⟩
  have injective : Function.Injective take := by
    rintro ⟨i,u⟩ ⟨j,v⟩ same
    have hit : middle i u=middle j v := congrArg Subtype.val same
    by_cases equal : i=j
    · subst j
      have a := lengths i
      have b := u.isLt
      have c := v.isLt
      have ij := (valid i).2.2.1.getVert_injOn
        (show u.val+1≤(paths i).length by omega)
        (show v.val+1≤(paths i).length by omega) hit
      exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel ij))
    exfalso
    apply separate i j equal (middle i u) ((paths i).getVert_mem_support _)
    rw [hit]
    exact (paths j).getVert_mem_support _
  have bound := Fintype.card_le_of_injective take injective
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at bound
  dsimp only [rest] at bound
  rw [Finset.card_compl,Finset.card_union_of_disjoint disjoint] at bound
  have inside := Finset.card_le_univ (ball x∪ball y)
  rw [Finset.card_union_of_disjoint disjoint] at inside
  have first := volume x
  have second := volume y
  omega

#print axioms distance_bound

theorem between {V : Type u} [Fintype V] {δ k t : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ ≤ degree G.Adj v)
    (network : ∀ S : Set V,S.ncard<k → (G.induce Sᶜ).Connected)
    (fit : k≤δ+1) (low : 2≤t) (dense : Fintype.card V<2*(δ+1)+k*(t-2))
    (connected : G.Connected) (x y : V) :
    ∃q:Nat,q ≤ t ∧ ∃P:Path G.Adj (q+1),
      P.vertex ⟨0,by omega⟩=x ∧ P.vertex ⟨q,by omega⟩=y := by
  classical
  obtain ⟨initial⟩:=connected.preconnected x y
  have existsLength:∃q:Nat,∃w:G.Walk x y,w.length=q:=⟨initial.length,initial,rfl⟩
  obtain ⟨w,equal⟩:=Nat.find_spec existsLength
  have optimal:∀r:G.Walk x y,w.length ≤ r.length := by
    intro r
    rw [equal]
    exact Nat.find_min' existsLength ⟨r,rfl⟩
  have restored:w.bypass=w:=(Walk.length_le_bypass_length_iff w).mp (optimal w.bypass)
  have simple:w.IsPath:=by rw [←restored];exact w.bypass_isPath
  have bound:=distance_bound G minimum network fit low dense w optimal
  refine ⟨w.length,bound,RoutePathTransport.toIndexed w simple,?_,?_⟩
  · exact w.getVert_zero
  · exact w.getVert_length


theorem triangle {V : Type u} [Fintype V] {δ k r : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ ≤ degree G.Adj v) (T : OddBase G 1)
    (stock : 5≤δ) (fit : k≤δ-3+1) (positive : 1≤k) (low : 2≤r)
    (dense : Fintype.card V-3<2*(δ-3+1)+k*(r-2))
    (connected : ∀ S : Set V,S.ncard<k+3 → (G.induce Sᶜ).Connected) :
    ∃ p : Nat,p≤r+2 ∧ Nonempty (Bicycle T p) := by
  classical
  let D:=InitialShortBicycle.baseVertices T
  have count : D.ncard=3 := InitialShortBicycle.baseVertices_card T
  have minimum' : ∀ z : ↥(Dᶜ),δ-3≤degree (G.induce Dᶜ).Adj z := by
    intro z
    have old:=minimum z.val
    have lost:=degree_after_deletion G D z
    omega
  have order:=complement_order D
  have dense' : Fintype.card ↥(Dᶜ)<2*(δ-3+1)+k*(r-2) := by omega
  have connected' : (G.induce Dᶜ).Connected := connected D (by omega)
  have robust := CoupledPathComponents.connected_after_deletion G (k:=k) (allowance:=3)
    connected D (by omega)
  let u:=T.path.vertex ⟨0,by omega⟩
  let v:=T.path.vertex ⟨1,by omega⟩
  have uv:u≠v := by
    intro same
    have indices:=congrArg Fin.val (T.path.injective same)
    change 0=1 at indices
    omega
  have many (a:V):2 ≤ outsideContacts T.path a := by
    have split:=TwoPathExtension.degree_split T.path a
    have contact:=TwoPathExtension.contacts_bound T.path a
    have min:=minimum a
    omega
  let X:={x:Outside T.path // G.Adj u x.val}
  let Y:={y:Outside T.path // G.Adj v y.val}
  obtain ⟨x⟩:Nonempty X:=Fintype.card_pos_iff.mp (by exact lt_of_lt_of_le (by decide:0<2) (many u))
  obtain ⟨y,different⟩:=(seedFact% Erdos556External.InitialShortBicycle.exists_value_ne)
    (fun y:Y=>y.val.val) (by intro a b same;exact Subtype.ext (Subtype.ext same)) (many v) x.val.val
  let xD:↥(Dᶜ):=⟨x.val.val,by rintro ⟨i,same⟩;exact x.val.property i same⟩
  let yD:↥(Dᶜ):=⟨y.val.val,by rintro ⟨i,same⟩;exact y.val.property i same⟩
  have differentD:xD≠yD:=by intro same;exact different (congrArg Subtype.val same).symm
  obtain ⟨q,bound,Q,firstQ,lastQ⟩:=between (G.induce Dᶜ) minimum' robust fit low dense' connected' xD yD
  have positive:1 ≤ q := by
    by_contra absent
    have index:(⟨0,by omega⟩:Fin (q+1))=⟨q,by omega⟩:=Fin.ext (by omega)
    exact differentD (firstQ.symm.trans ((congrArg Q.vertex index).trans lastQ))
  let pool:List V:=(Finset.univ:Finset ↥(Dᶜ)).toList.map Subtype.val
  have outside:∀z∈pool,z∉D := by
    intro z member
    obtain ⟨w,_,same⟩:=List.mem_map.mp member
    exact same ▸ w.property
  let route:LayerRoutes.Route G.Adj pool q x.val.val y.val.val :=
    { path:={
        vertex:=fun i=>(Q.vertex i).val
        injective:=by intro i j same;exact Q.injective (Subtype.ext same)
        step:=by intro i;exact Q.step i }
      starts:=congrArg Subtype.val firstQ
      ends:=congrArg Subtype.val lastQ
      inside:=by intro i;exact List.mem_map.mpr ⟨Q.vertex i,by simp,rfl⟩ }
  have uIn:u∈D:=⟨⟨0,by omega⟩,rfl⟩
  have vIn:v∈D:=⟨⟨1,by omega⟩,rfl⟩
  have uFresh:u∉pool:=fun member=>outside u member uIn
  have vFresh:v∉u::pool := by
    intro member
    rcases List.mem_cons.mp member with same|old
    · exact uv same.symm
    · exact outside v old vIn
  let framed:=(route.prepend u uFresh x.property).append v vFresh y.property.symm
  let B:Bicycle T (q+1+1):=
    { long:=by omega
      standard:=framed.path
      first:=framed.starts
      last:=framed.ends
      clean:=by
        intro i j same
        have member:=framed.inside i
        rw [same] at member
        rcases List.mem_cons.mp member with atV|rest
        · right
          have equal:=T.path.injective atV
          exact congrArg Fin.val equal
        · rcases List.mem_cons.mp rest with atU|old
          · left
            have equal:=T.path.injective atU
            exact congrArg Fin.val equal
          · exact False.elim (outside _ old ⟨j,rfl⟩) }
  exact ⟨q+1+1,by omega,⟨B⟩⟩


theorem at14 {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ ≤ degree G.Adj v) (T : OddBase G 1)
    (stock : 7≤δ) (size : Fintype.card V≤53) (dense : Fintype.card V+4≤4*δ)
    (connected : ∀ S : Set V,S.ncard<8 → (G.induce Sᶜ).Connected) :
    ∃ p : Nat,p≤11 ∧ Nonempty (Bicycle T p) :=
  triangle (k:=5) (r:=9) G minimum T (by omega) (by omega) (by decide) (by decide)
    (by omega) connected

theorem at12 {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ ≤ degree G.Adj v) (T : OddBase G 1)
    (stock : 7≤δ) (size : Fintype.card V≤45) (dense : Fintype.card V+4≤4*δ)
    (connected : ∀ S : Set V,S.ncard<8 → (G.induce Sᶜ).Connected) :
    ∃ p : Nat,p≤9 ∧ Nonempty (Bicycle T p) :=
  triangle (k:=5) (r:=7) G minimum T (by omega) (by omega) (by decide) (by decide)
    (by omega) connected

theorem at10 {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ ≤ degree G.Adj v) (T : OddBase G 1)
    (stock : 8≤δ) (size : Fintype.card V≤37) (dense : Fintype.card V+4≤4*δ)
    (connected : ∀ S : Set V,S.ncard<9 → (G.induce Sᶜ).Connected) :
    ∃ p : Nat,p≤7 ∧ Nonempty (Bicycle T p) :=
  triangle (k:=6) (r:=5) G minimum T (by omega) (by omega) (by decide) (by decide)
    (by omega) connected

#print axioms between
#print axioms triangle
#print axioms at14
#print axioms at12
#print axioms at10
end Erdos556External.SmallSeedBicycle
