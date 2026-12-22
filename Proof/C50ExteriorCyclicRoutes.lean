module
import all Erdos556External.Even47ExteriorRoutes
import all Erdos556External.EvenExteriorBlock
import all EvenCyclicDepartureCapacity
import all Erdos556External.RootedThreePathsDense

/-! Christian Hissibini, private candidate. The number of disjoint
paths is chosen from the actual standard-path length. The endpoints
and interiors used in the two joins are retained. -/
namespace Erdos556External.C50ExteriorCyclicRoutes

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

theorem route_from_block {V : Type u} [Fintype V] {p arrivals threshold width : Nat} (G : SimpleGraph V)
    (connected : ∀ S : Set V, S.ncard<arrivals → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (D : EvenExteriorBlock.Block G P threshold)
    (large : 7≤threshold) (positive : 0<arrivals)
    (arrive : arrivals≤threshold) (room : arrivals≤p+1) (wide : 8≤width)
    (enough : EvenCyclicDepartureCapacity.Enough p width arrivals) :
    ∃ i j : Fin (p+1), i.val+8≤j.val ∧ j.val≤ i.val+width ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  classical
  let label : Fin D.order → V := fun i=>(D.labels i).val
  have injLabel : Function.Injective label := fun _ _ same=>D.injective (Subtype.ext same)
  let A : Finset V := Finset.univ.image P.vertex
  let B : Finset V := Finset.univ.image label
  have sizeA : A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  have sizeB : B.card=D.order := by
    simp only [B,Finset.card_image_of_injective _ injLabel,Finset.card_univ,Fintype.card_fin]
  have outside (k : Fin (p+1)) : P.vertex k∉B := by
    intro member
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
    exact (D.labels i).property k same.symm
  let d := arrivals
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩ :=
    RoutePathTransport.recruit_indexed G d (fun S small=>connected S (by omega))
      A B (by rw [sizeA];dsimp only [d];omega) (by rw [sizeB];have h:=D.large;dsimp only [d];omega)
  have onP (r : Fin d) : ∃ i : Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  let f : Fin d → Fin (p+1) := fun r=>Classical.choose (onP r)
  have realizes (r : Fin d) : P.vertex (f r)=a r := Classical.choose_spec (onP r)
  have injF : Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizes r).symm.trans ((congrArg P.vertex same).trans (realizes s))
  obtain ⟨i,j,separated,width⟩ := EvenCyclicDepartureCapacity.select (d := d) (by dsimp only [d];omega) wide enough f injF
  have different : i≠j := by intro same;subst j;omega
  obtain ⟨u,_,firstIn⟩ := Finset.mem_image.mp (valid i).2.1
  obtain ⟨v,_,lastIn⟩ := Finset.mem_image.mp (valid j).2.1
  have uv : u≠v := by
    intro eq
    exact different (injectB (firstIn.symm.trans ((congrArg label eq).trans lastIn)))
  have blockSize : 7≤D.order := Nat.le_trans large D.large
  have blockDensity : 6*(D.order-1)<2*D.graph.edgeCount :=
    Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right (D.order-1) (show 6≤threshold-1 by omega)) D.dense
  obtain ⟨q,qLong,T,first,last⟩ := RootedThreePathsDense.rooted_in_dense_block blockSize
    D.graph D.connected blockDensity u v uv
  let Q : Path G.Adj (q+1) :=
    ⟨label ∘ T.vertex,injLabel.comp T.injective,fun t=>(D.edges _ _).mp (T.step t)⟩
  have startQ : Q.vertex ⟨0,by omega⟩=b i := (congrArg label first).trans firstIn
  have endQ : Q.vertex ⟨q,by omega⟩=b j := (congrArg label last).trans lastIn
  have contained (t : Fin (q+1)) : Q.vertex t∈B :=
    Finset.mem_image.mpr ⟨T.vertex t,Finset.mem_univ _,rfl⟩
  have apart (r : Fin (p+1)) (s : Fin (q+1)) : P.vertex r≠Q.vertex s :=
    fun same=>outside r (same.symm ▸ contained s)
  have cleanP (r : Fin d) (t : Fin (length r+1)) (s : Fin (p+1))
      (same : (paths r).vertex t=P.vertex s) : (paths r).vertex t=P.vertex (f r) := by
    have member : (paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizes r).symm
  have cleanFirst (t : Fin (length i+1)) (s : Fin (q+1))
      (same : (paths i).vertex t=Q.vertex s) : (paths i).vertex t=Q.vertex ⟨0,by omega⟩ :=
    ((valid i).2.2.2.2.2 t (same.symm ▸ contained s)).trans startQ.symm
  have cleanLast (t : Fin (length j+1)) (s : Fin (q+1))
      (same : (paths j).vertex t=Q.vertex s) : (paths j).vertex t=Q.vertex ⟨q,by omega⟩ :=
    ((valid j).2.2.2.2.2 t (same.symm ▸ contained s)).trans endQ.symm
  obtain ⟨n,routeLong,R,cross,enter,leave⟩ := CompatibleExteriorRoute.from_two_routes
    (fun _ _ edge=>edge.symm) P Q apart (f i) (f j) ⟨0,by omega⟩ ⟨q,by omega⟩
    (paths i) (paths j) ((valid i).2.2.1.trans (realizes i).symm)
    ((valid i).2.2.2.1.trans startQ.symm) ((valid j).2.2.1.trans (realizes j).symm)
    ((valid j).2.2.2.1.trans endQ.symm) (cleanP i) (cleanP j)
    cleanFirst cleanLast (disjoint i j different) (Or.inl (by simpa using qLong))
  exact ⟨f i,f j,separated,width,n,routeLong,R,cross,enter,leave⟩

#print axioms route_from_block

end Erdos556External.C50ExteriorCyclicRoutes
