module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import all Even18SeedBicycle
import all C26PathRows
import all C26ShortAdvance
import all ShortBicycleGrowth

namespace Erdos556External.TeamC26Bicycle

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false

macro "c28Triangle%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

def Closer : Prop :=
  ∀ {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (order : Fin 102),
    52≤order.val →
    (∀ v,C26ProfileTables.degree order.val-1≤degree G.Adj v) →
    Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C26ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    ∀ plan : C26DeparturePlan.Plan order.val (C26ProfileTables.degree order.val) (C26ProfileTables.links order.val) p,
    16≤p → p≤23 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),(∀ a b,P.vertex a≠Q.vertex b) →
    (∀ r : Nat,7≤r → r+2≤plan.width → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R) →
    ∀ (i j : Fin (p+1)), i.val+8≤ j.val → j.val≤ i.val+plan.width →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) → Extends P

def LongDetours : Prop :=
  ∀ {V : Type} [Fintype V] {s d p q : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → Fintype.card V=s-1 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ i j,P.vertex i≠Q.vertex j) → 7≤q →
    ((∃ a,4≤a ∧ a≤6 ∧ TeamC32LongDetours.LongMargin s d p q a) ∨ C26DeparturePlan.additional s d p q) →
    Extends P ∨ OutsideExtension P Q

theorem cycle_of_triangle {V : Type} [Fintype V] (G : SimpleGraph V)
    (ordinaryClose : Closer) (advanceLong : LongDetours) (order : Fin 102) (lower : 52≤order.val)
    (size : Fintype.card V=order.val)
    (minimum : ∀ v, C26ProfileTables.degree order.val≤degree G.Adj v)
    (connected : ∀ S : Set V, S.ncard<C26ProfileTables.links order.val → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 26 := by
  classical
  let δ := C26ProfileTables.degree order.val
  let links := C26ProfileTables.links order.val
  have checked : ∀ s : Fin 102,52≤s.val →
      s.val+4≤4*C26ProfileTables.degree s.val ∧ 19≤C26ProfileTables.degree s.val ∧
      8≤C26ProfileTables.links s.val := by decide +kernel
  obtain ⟨density,degreeFloor,linkFloor⟩ := checked order lower
  change order.val+4≤4*δ at density
  change 19≤δ at degreeFloor
  change 8≤links at linkFloor
  let T : OddBase G 1 :=
    ⟨by decide,by decide,triangle,close,fun _ positive _ _=>positive⟩
  obtain ⟨initialOrder,short,initial⟩ := Even18SeedBicycle.short_bicycle G minimum T
    (by omega) (by omega) (fun S small => connected S (by omega))
  let admits := fun p : Nat=>Nonempty (Bicycle T p)
  let p := Nat.findGreatest admits 23
  have pCap : p≤23 := Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p) :=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=23) (by omega) initial
  obtain ⟨B⟩ := existsB
  have optimal (q : Nat) (room : q≤23) (witness : Nonempty (Bicycle T q)) : q≤p :=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩ :=
      (c28Triangle% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤23
    · have bound := optimal (p+d) room ⟨longer⟩
      omega
    · have pair := BicycleCyclePair.cycles T longer
      rcases (show p+d=24 ∨ p+d=25 by omega) with first | last
      · exact cycleFree (by simpa only [show p+d+1+1=26 by omega] using pair.2)
      · exact cycleFree (by simpa only [show p+d+1=26 by omega] using pair.1)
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
  have margin : Fintype.card ↥(Dᶜ)+1≤4*(δ-1) := by omega
  have network : ∀ S : Set ↥(Dᶜ),S.ncard<links-1 → (G0.induce Sᶜ).Connected :=
    CoupledPathComponents.connected_after_deletion G (k:=links-1) (allowance:=1)
      (fun U few=>connected U (by omega)) D (by omega)
  have absent0 : ¬Extends P := absent
  have localSize : Fintype.card ↥(Dᶜ)=order.val-1 := by omega
  have pFrom : EvenAdaptiveDetourNumbers.pathStart (Fintype.card V) δ≤p := by
    by_contra! early
    unfold EvenAdaptiveDetourNumbers.pathStart at early
    have first := Nat.min_le_left (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    have last := Nat.min_le_right (4*(δ-1)-(Fintype.card V-1)-4) (δ-3)
    exact absent0 ((c28Triangle% Erdos556External.TriangleEvenCycle116.short_extension)
      G0 minimum0 P B.long (by omega) (by omega))
  have pLong : 16≤p := by
    by_contra! short
    have growth := C26ShortAdvance.advance G0 order lower localSize minimum0 network P
      B.long (by omega)
    obtain ⟨d,positive,small,witness⟩ := ShortBicycleGrowth.fixed_base T B growth
    have bound := optimal (p+d) (by omega) witness
    omega
  have scheduled := C26PathBook.paths order lower
  obtain ⟨chosen⟩ := scheduled p pLong pCap (by simpa only [size] using pFrom)
  rcases C26DeparturePlan.route G0 P chosen localSize minimum0 absent0 network pLong pCap
    with ⟨i,j,apart,near,q,long,Q,fresh,enter,leave⟩ | small
  · have longer (r : Nat) (rLong : 7≤r) (rBudget : r+2≤chosen.width)
        (R : Path G0.Adj (r+1)) (clean : ∀ a b,P.vertex a≠R.vertex b) :
        Extends P ∨ OutsideExtension P R :=
      advanceLong G0 minimum0 localSize P R clean rLong (chosen.detours r rLong rBudget)
    exact absent0 (ordinaryClose G0 order lower minimum0 localSize network chosen pLong pCap
      long P Q fresh longer i j apart near enter leave)
  rcases BicycleLengthBound.path_length_cases (δ := δ-1) G0 minimum0 P absent0 small with spanning | sparse
  · omega
  · omega

#print axioms cycle_of_triangle

end Erdos556External.TeamC26Bicycle
