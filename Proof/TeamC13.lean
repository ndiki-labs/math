module
import all C13Close
import all Erdos556External.BicycleLengthBound
import all ShortBicycleGrowth
import all SmallThreeBalls
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC13
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem cycle_of_triangle {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (lower : 25≤Fintype.card V)
    (density : Fintype.card V+2≤4*δ) (degreeFloor : 10≤δ)
    (volume : Fintype.card V-3<3*(δ-3+1+4)+4)
    (connected : ∀ S : Set V,S.ncard<7 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 13 := by
  classical
  obtain ⟨T,initialOrder,short,initial⟩ := SmallThreeBalls.seed (k:=4) G minimum
    (by omega) (fun S few=>connected S (by omega)) (by omega) triangle close
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits 10
  have pCap : p≤10 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=10) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤10) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  let D := T.deleted
  have deleted : D={T.path.vertex ⟨2,by decide⟩} := by
    ext v
    constructor
    · rintro ⟨j,hj,rfl⟩
      have index : j=(⟨2,by decide⟩ : Fin 3) := Fin.ext (by
        change j.val=2
        change j.val≠0 ∧ j.val≠1 at hj
        have h := j.isLt
        omega)
      simp only [index,Set.mem_singleton_iff]
    · intro member
      have same : v=T.path.vertex ⟨2,by decide⟩ := Set.mem_singleton_iff.mp member
      exact ⟨⟨2,by decide⟩,by decide,same.symm⟩
  have removed : D.ncard=1 := by rw [deleted];simp
  let G0 := G.induce Dᶜ
  let P : Path G0.Adj (p+1) := B.standardDeleted
  have minimum0 (v : ↥(Dᶜ)) : δ-1≤degree G0.Adj v := by
    have old := minimum v.val
    have loss : degree G.Adj v.val≤degree G0.Adj v+1 := by
      simpa only [removed] using degree_after_deletion G D v
    omega
  have order0 : Fintype.card ↥(Dᶜ)+1=Fintype.card V := by
    simpa only [removed] using complement_order D

  have margin : Fintype.card ↥(Dᶜ)≤4*(δ-1)+1 := by omega
  have network : ∀ S : Set ↥(Dᶜ),S.ncard<6 → (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=6) (allowance:=1)
      (fun U few=>connected U (by omega)) D (by omega)
  have noGrowth : ¬ShortExteriorSplice.ExtendsBy P (12-p) := by
    intro growth
    obtain ⟨d,positive,small,witness⟩ := ShortBicycleGrowth.fixed_base T B growth
    by_cases room : p+d≤10
    · have bound := optimal (p+d) room witness
      omega
    obtain ⟨grown⟩ := witness
    have pair := BicycleCyclePair.cycles T grown
    rcases (show p+d=11 ∨ p+d=12 by omega) with first|last
    · exact cycleFree (by simpa only [show p+d+1+1=13 by omega] using pair.2)
    exact cycleFree (by simpa only [show p+d+1=13 by omega] using pair.1)
  have absent0 : ¬Extends P := by
    rintro ⟨d,lo,hi,R,h,t⟩
    exact noGrowth ⟨d,lo,by omega,R,h,t⟩
  rcases C13Departure.route G0 P minimum0 absent0 network (by omega) B.long pCap with
    ⟨i,j,gap,q,long,Q,fresh,enter,leave⟩ | small
  · obtain ⟨r,lo,hi,R,first,last,apart,shortest⟩:=C13Min.shorten G0 minimum0 margin B.long pCap
      P Q fresh noGrowth long
    have h : (P.vertex 0).val=T.path.vertex 0:=B.first
    have t : (P.vertex (Fin.last p)).val=T.path.vertex 1:=B.last
    have start : G0.Adj (P.vertex i) (R.vertex 0) := first.symm ▸ enter
    have finish : G0.Adj (R.vertex (Fin.last r)) (P.vertex j) := last.symm ▸ leave
    refine C13Close.close minimum density cycleFree deleted P R ?_ ?_ ?_ apart noGrowth
      shortest i j start finish lo hi gap
    · rw [h,t];exact T.path.step 0
    · rw [h];exact T.close.symm
    rw [t];exact T.path.step 1
  rcases BicycleLengthBound.path_length_cases (δ:=δ-1) G0 minimum0 P absent0 small with spanning|sparse
  · omega
  · omega

theorem ramsey : RamseyProperty 13 49 := by
  classical
  intro colour sym
  by_contra absent
  obtain ⟨blue,K,triangle,network⟩:=C13Triangle.frontier colour sym absent
  apply triangle
  intro x hx y hy z hz xy yz zx
  let G := colourGraph colour sym blue
  let L:=K.vertices
  let V:={v : Fin 49 // v∈L}
  let H : SimpleGraph V:=(InitialCoreConnectivity.actualGraph G).induce {v|v∈L}
  let δ:=C13DenseCore.floor L.length
  have minimum (v : V) : δ≤degree H.Adj v := by
    have same:=family_degree G L K.once v
    have sameCard {α : Type} (left right : Fintype α) :
        @Fintype.card α left = @Fintype.card α right :=
      (@Nat.card_eq_fintype_card α left).symm.trans (@Nat.card_eq_fintype_card α right)
    exact (K.minimum _ v.property).trans_eq (same.symm.trans (sameCard _ _))
  have size : Fintype.card V=L.length :=family_order L K.once
  have lower : 25≤L.length:=K.lower
  have upper : L.length≤49:=K.upper
  have valid : Fintype.card V+2≤4*δ ∧ 10≤δ ∧ Fintype.card V-3<3*(δ-3+1+4)+4 := by
    unfold δ C13DenseCore.floor;split_ifs <;>omega
  have connected : ∀ S : Set V,S.ncard<7 → (H.induce Sᶜ).Connected := by
    intro S small
    exact network S (by unfold C13DenseCore.links;split_ifs <;>omega)
  let u : V:=⟨x,hx⟩
  let v : V:=⟨y,hy⟩
  let w : V:=⟨z,hz⟩
  have uv : H.Adj u v:=xy
  have vw : H.Adj v w:=yz
  have wu : H.Adj w u:=zx
  let R : Path H.Adj 3 := Erdos556.IndexedPaths.ofList [u,v,w]
    ⟨by simp [List.nodup_cons,uv.ne,vw.ne,wu.symm.ne],
      .cons uv (.cons vw (.single _))⟩ rfl
  obtain ⟨C,once,rim⟩:=cycle_of_triangle H minimum (by omega) valid.1 valid.2.1 valid.2.2 connected R wu
  apply absent
  let actual : Fin 13 → Fin 49 := fun i=>((Fintype.equivFin V).symm (C i)).val
  refine ⟨actual,?_,blue,fun i=>(rim i).2⟩
  intro i j same
  exact once ((Fintype.equivFin V).symm.injective (Subtype.ext same))

theorem annexA : AnnexA 13 49 := (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r : Nat, IsCycleRamseyNumber 13 r ∧ r≤49 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms cycle_of_triangle
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC13
