module
import all Erdos556External.ActualExteriorComponents26
import all Erdos556External.ModerateOddSeed
import all Erdos556External.CoupledPathComponents
import all Erdos556External.BicycleCyclePair
import Mathlib.Data.Nat.Find

/-! Private selected high-connectivity even graph branch, Christian Hissibini.
r85 threshold116: actual triangle, connectivity26 and stated degree/order
budgets imply C_(2k). The SAME triangle base is retained through bounded
maximum recruitment. Actual minimal-colouring graph/triangle recruitment
and the smaller-separator branch remain separate obligations.
DRAFT until all kernel/type/axiom/admission gates pass. -/
namespace Erdos556External.TriangleEvenCycle116
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

private theorem extend_fixed_base {V : Type u} {G : SimpleGraph V} {t p : Nat}
    (T : OddBase G t) (B : Bicycle T p) (extension : Extends B.standardDeleted) :
    ∃ d : Nat,1≤d ∧ d≤2 ∧ Nonempty (Bicycle T (p+d)) := by
  obtain ⟨d,one,two,R,first,last⟩:=extension
  let L : Path G.Adj (p+d+1):={
    vertex:=fun i=>(R.vertex i).val
    injective:=by intro i j same;exact R.injective (Subtype.ext same)
    step:=fun i=>R.step i }
  have start : L.vertex ⟨0,by omega⟩=T.path.vertex ⟨0,by have:=T.positive;omega⟩:=
    (congrArg Subtype.val first).trans B.first
  have finish : L.vertex ⟨p+d,by omega⟩=T.path.vertex ⟨t,by have:=T.positive;omega⟩:=
    (congrArg Subtype.val last).trans B.last
  have clean : ∀ i j,L.vertex i=T.path.vertex j → j.val=0 ∨ j.val=t := by
    intro i j same
    by_contra other
    have outside : j.val≠0 ∧ j.val≠t:=by simpa only [not_or] using other
    exact (R.vertex i).property ⟨j,outside,same.symm⟩
  exact ⟨d,one,two,⟨{
    long:=by have:=B.long;omega
    standard:=L
    first:=start
    last:=finish
    clean:=clean }⟩⟩

private theorem short_extension {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (long : 3≤p) (enough : p+3≤δ)
    (budget : Fintype.card V+p+5≤4*δ) : Extends P := by
  classical
  have m0:=minimum (P.vertex ⟨0,by omega⟩)
  have m3:=minimum (P.vertex ⟨3,by omega⟩)
  have d0:=degree_split P (P.vertex ⟨0,by omega⟩)
  have d3:=degree_split P (P.vertex ⟨3,by omega⟩)
  have c0:=contacts_bound P (P.vertex ⟨0,by omega⟩)
  have c3:=contacts_bound P (P.vertex ⟨3,by omega⟩)
  have many0 : 2≤outsideContacts P (P.vertex ⟨0,by omega⟩):=by omega
  have many3 : 2≤outsideContacts P (P.vertex ⟨3,by omega⟩):=by omega
  let X:={x : Outside P // G.Adj (P.vertex ⟨0,by omega⟩) x.val}
  let Y:={y : Outside P // G.Adj (P.vertex ⟨3,by omega⟩) y.val}
  obtain ⟨x⟩ : Nonempty X:=Fintype.card_pos_iff.mp (by
    change 0<outsideContacts P (P.vertex ⟨0,by omega⟩)
    omega)
  obtain ⟨y,different⟩:=(componentFact% Erdos556External.GraphPathComponents.exists_value_ne)
    (fun y : Y=>y.val.val) (by intro a b same;exact Subtype.ext (Subtype.ext same))
    (by exact many3) x.val.val
  have dx:=minimum x.val.val
  have dy:=minimum y.val.val
  have d1:=minimum (P.vertex ⟨1,by omega⟩)
  have d2:=minimum (P.vertex ⟨2,by omega⟩)
  apply PathExtension.extend_from_four_degrees (edge:=G.Adj)
    (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) P 0 (by omega)
    x.val.val y.val.val (Ne.symm different) x.val.property y.val.property x.property y.property.symm
  change Fintype.card V+p+5≤degree G.Adj x.val.val+degree G.Adj (P.vertex ⟨1,by omega⟩)+
    degree G.Adj (P.vertex ⟨2,by omega⟩)+degree G.Adj y.val.val
  omega

theorem cycle_of_triangle {V : Type u} [Fintype V] {k δ b : Nat}
    (G : SimpleGraph V) (large : 116≤k) (bLong : 20≤b) (kCap : k≤6*b+1)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (orderLower : 4*k-1≤Fintype.card V) (density : Fintype.card V+4*b≤4*δ)
    (connected : ∀ S : Set V,S.ncard<26 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength (2*k) := by
  classical
  have degreeLower : k+b≤δ:=by omega
  let T : OddBase G 1:={
    positive:=by decide
    small:=by decide
    path:=triangle
    close:=close
    shortest:=fun s positive _ _=>positive }
  obtain ⟨initialOrder,short,initial⟩:=ModerateOddSeed.short_bicycle G minimum (by omega)
    (fun S small=>connected S (by omega)) T
  let admits:=fun p : Nat=>Nonempty (Bicycle T p)
  let p:=Nat.findGreatest admits (2*k-3)
  have pCap : p≤2*k-3:=Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p):=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=2*k-3) (by omega) initial
  obtain ⟨B⟩:=existsB
  have optimal (q : Nat) (room : q≤2*k-3) (witness : Nonempty (Bicycle T q)) : q≤p:=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩:=extend_fixed_base T B extension
    by_cases room : p+d≤2*k-3
    · have bound:=optimal (p+d) room ⟨longer⟩
      omega
    · have pair:=BicycleCyclePair.cycles T longer
      rcases (show p+d=2*k-2 ∨ p+d=2*k-1 by omega) with first|last
      · have exactLength : p+d+1+1=2*k:=by omega
        exact cycleFree (by simpa only [exactLength] using pair.2)
      · have exactLength : p+d+1=2*k:=by omega
        exact cycleFree (by simpa only [exactLength] using pair.1)
  let D:=T.deleted
  have deleted : D={T.path.vertex ⟨2,by decide⟩} := by
    ext v
    constructor
    · rintro ⟨j,hj,rfl⟩
      have index : j=(⟨2,by decide⟩ : Fin 3):=Fin.ext (by
        change j.val=2
        change j.val≠0 ∧ j.val≠1 at hj
        have:=j.isLt
        omega)
      simp only [index,Set.mem_singleton_iff]
    · intro member
      have same : v=T.path.vertex ⟨2,by decide⟩:=Set.mem_singleton_iff.mp member
      exact ⟨⟨2,by decide⟩,by decide,same.symm⟩
  have removed : D.ncard=1:=by rw [deleted];simp
  let G0:=G.induce Dᶜ
  let P : Path G0.Adj (p+1):=B.standardDeleted
  have minimum0 : ∀ v,δ-1≤degree G0.Adj v := by
    intro v
    have old:=minimum v.val
    have loss : degree G.Adj v.val≤degree G0.Adj v+1 := by
      simpa only [removed] using degree_after_deletion G D v
    omega
  have order0 : Fintype.card ↥(Dᶜ)+1=Fintype.card V := by
    simpa only [removed] using complement_order D
  have connected0 : ∀ S : Set ↥(Dᶜ),S.ncard<25 → (G0.induce Sᶜ).Connected:=
    CoupledPathComponents.connected_after_deletion G (k:=25) (allowance:=1)
      connected D (by omega)
  have absent0 : ¬Extends P:=absent
  have long : 3≤p:=B.long
  by_cases shortPath : p<61
  · exact absent0 (short_extension G0 minimum0 P long (by omega) (by omega))
  · have components:=ActualExteriorComponents26.components_le_two (m:=k-2)
      G0 minimum0 (by omega) bLong (by omega) (by omega) (by omega)
      connected0 P (by omega) (by omega) absent0
    have alternatives:=BicycleLengthBound.path_length_cases G0 minimum0 P absent0 components
    rcases alternatives with all|many
    · omega
    · omega

#check cycle_of_triangle
#print axioms cycle_of_triangle
end Erdos556External.TriangleEvenCycle116
