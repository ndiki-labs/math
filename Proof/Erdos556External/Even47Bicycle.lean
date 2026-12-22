module
public meta import Lean.PrivateName
import all Erdos556External.Even47ActualCore
import all Erdos556External.Even47ExteriorRoutes
import all Erdos556External.Even47Recurrence
import all Erdos556External.TriangleEvenCycle116
import all Erdos556External.SeedBicycleWithDeletionBudget

/-! Christian Hissibini, private. The actual finite-window graph
consumer. The selected departure and exterior route need no graph
assumption beyond the recruited core. Only the lower-margin detour
theorem and the terminal recurrence check remain at the root. -/
namespace Erdos556External.Even47Bicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension Even47Numerics
set_option autoImplicit false
universe u

macro "evenBicycleFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

def CloseDetour (k : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] {p q δ : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → k+5≤δ → Fintype.card V+21≤4*δ →
    17≤p → p≤2*k-3 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ a b,P.vertex a≠Q.vertex b) →
      ∀ i j : Fin (p+1),i.val+8≤j.val → j.val ≤ i.val+Even47DeparturePairs.upper p →
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) →
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) → Extends P

theorem cycle_of_triangle {V : Type} [Fintype V] {k δ : Nat} (G : SimpleGraph V)
    (large : 47≤k) (reconnect : CloseDetour k)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (orderLower : 4*k-2<Fintype.card V) (density : Fintype.card V+24≤4*δ)
    (connected : ∀ S : Set V,S.ncard<26 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength (2*k) := by
  classical
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := SeedBicycleWithDeletionBudget.short_bicycle G minimum T
    (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits (2*k-3)
  have pCap : p≤2*k-3 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=2*k-3) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤2*k-3) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (evenBicycleFact% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤2*k-3
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=2*k-2 ∨ p+d=2*k-1 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=2*k by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=2*k by omega] using pair.1)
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
  have margin : Fintype.card ↥(Dᶜ)+21≤4*(δ-1) := by omega
  have lower : k+5≤δ-1 := by omega
  have connected0 (S : Set ↥(Dᶜ)) (small : S.ncard<25) : (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=25) (allowance:=1)
      connected D (by omega) S small
  have absent0 : ¬Extends P := absent
  have pLong : 17≤p := by
    by_contra shortPath
    exact absent0 ((evenBicycleFact% Erdos556External.TriangleEvenCycle116.short_extension)
      G0 minimum0 P B.long (by omega) (by omega))
  rcases ActualExteriorBlock26.recruit G0 minimum0 P (by omega) absent0 with inhabitedBlock | small
  · obtain ⟨block⟩ := inhabitedBlock
    obtain ⟨i,j,apart,near,q,long,Q,fresh,enter,leave⟩ :=
      Even47ExteriorRoutes.route_from_block G0 connected0 P pLong block
    exact absent0 (reconnect G0 minimum0 lower margin pLong pCap long P Q fresh i j apart near enter leave)
  rcases BicycleLengthBound.path_length_cases G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

theorem ramsey_from_profile {k : Nat} (large : 47≤k)
    (profile : Profile k) (reconnect : CloseDetour k) : RamseyProperty (2*k) (4*(2*k)-3) := by
  classical
  have ambient : 4*(2*k)-3=order k := by unfold order;omega
  rw [ambient]
  intro colour symmetric
  by_contra absence
  obtain ⟨c,K,triangle,closing⟩ := Even47ActualCore.recruit large profile colour symmetric absence
  let V := {v : Fin (order k) // v∈K.vertices}
  let delta := quarterCeil K.vertices.length+6
  have size : Fintype.card V=K.vertices.length := family_order K.vertices K.distinct
  have orderLower : 4*k-2<Fintype.card V := by rw [size];exact K.lower
  have density : Fintype.card V+24≤4*delta := by rw [size];unfold delta quarterCeil;omega
  have minimum (v : V) : delta≤degree K.graph.Adj v := by
    have reference := family_degree (colourGraph colour symmetric c) K.vertices K.distinct v
    have degreeEq : degree K.graph.Adj v=(colourGraph colour symmetric c).degreeIn K.vertices v.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [degreeEq]
    exact K.degree v.val v.property
  have found := cycle_of_triangle K.graph large reconnect minimum orderLower density
    (K.connected_after_deletion large) triangle closing
  exact absence (K.cycle_to_colour found)

theorem ramsey_half {k : Nat} (large : 47≤k)
    (terminal : 3*Even47Recurrence.cap k (order k)<pairs (order k))
    (reconnect : CloseDetour k) : RamseyProperty (2*k) (4*(2*k)-3) := by
  obtain ⟨profile⟩ := Even47Recurrence.profile terminal
  exact ramsey_from_profile large profile reconnect

#print axioms ramsey_from_profile
#print axioms cycle_of_triangle
#print axioms ramsey_half

end Erdos556External.Even47Bicycle
