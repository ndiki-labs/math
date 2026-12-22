module
public meta import Lean.PrivateName
import all OddDiagonalGapBudget
import all Odd36CrossCharge
import all Erdos556External.Even47DetourIncidence
import all OddDetourWitnessBounds

namespace Erdos556External.Odd28TriangleFanBudgetFar10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "odd75TriangleSixFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem cover {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ) (pathLong : 52≤p)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (h : Nat) (room : h+3≤q)
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 2) :
    let B := gapRows (liftOutside P Q apart) h (by omega) (fan.vertices 0).val (fan.vertices 1).val
    let row (r : Fin 4) (z : Exterior P Q apart) := G.Adj (B r).val z.val.val
    let f := contacts Q (fan.vertices 0).val.val+contacts Q (fan.vertices 1).val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)
    (q+14)≤f ∧ ∀ U : Finset (Exterior P Q apart),(∀ z∈U,∀ r,¬row r z) → U.card+(q+14)≤f := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let U := firstRows T h room
  let b := fan.vertices 0
  let c := fan.vertices 1
  let B := gapRows T h (by omega) b.val c.val
  let row (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
  have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
  have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
  have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
    (fan.distinct (Subtype.ext same))
  have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
  have bi : outsideEdge P b.val (U fan.first) := (fan.starts 0).symm
  have bj : outsideEdge P b.val (U fan.last) := (fan.ends 0).symm
  have ci : outsideEdge P c.val (U fan.first) := (fan.starts 1).symm
  have cj : outsideEdge P c.val (U fan.last) := (fan.ends 1).symm
  rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
    fan.first fan.last ordered bi bj ci cj with ready | carrier
  · exact False.elim (noLift ready)
  obtain ⟨s,short,S,w,injective,physical⟩ := carrier
  have budgetB : fourSum (fun r=>contacts P (B r).val)+8≤p+6 := by
    have paid := OddDiagonalGapBudget.family G P (forgetOutside P S)
      (fun i j=>(S.vertex j).property i) noStandard w injective
    have eight : 8≤(p+s+1)/(s+2) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<s+2)).mpr
      omega
    have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    have expanded : fourSum (fun r=>contacts P (B r).val)+(p+s+1)/(s+2)≤p+s+1 := by
      have same (r : Fin 4) : (forgetOutside P S).vertex (w r)=(B r).val :=
        congrArg Subtype.val (physical r)
      simpa [four,fourSum,Nat.add_assoc,same] using paid
    omega
  let one : Fin (q+1) := ⟨h+1,by omega⟩
  let two : Fin (q+1) := ⟨h+2,by omega⟩
  have lastCount := four_split G minimum P Q apart B
  have order := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at order
  unfold fourSum at lastCount budgetB
  dsimp only at lastCount budgetB
  rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
    exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
  change _≤_+(contacts Q b.val.val+contacts Q c.val.val+
    contacts Q (Q.vertex one)+contacts Q (Q.vertex two))+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at lastCount
  have disjoint (r s : Fin 4) (separate : r≠s) (z : Z) : ¬(row r z ∧ row s z) := by
    intro both
    have notSame : r.val≠s.val := fun eq=>separate (Fin.ext eq)
    by_cases order : r.val<s.val
    · exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
        fan.first fan.last ordered bi bj ci cj r s order z.val z.property both.1 both.2)
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj s r (by omega) z.val z.property both.2 both.1)
  have sumCard :
      Fintype.card (Σ r : Fin 4,{z : Z // row r z})=
        Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
    rw [Fintype.card_sigma]
    have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    simp [all,Nat.add_assoc]
  have slack (U : Finset Z) (missed : ∀ z∈U,∀ r,¬row r z) :
      Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}+U.card≤Fintype.card Z := by
    let send : (Σ r : Fin 4,{z : Z // row r z}) ⊕ ↥U → Z :=
      Sum.elim (fun pair=>pair.2.val) Subtype.val
    have injective : Function.Injective send := by
      rintro (⟨r,u⟩|u) (⟨s,v⟩|v) same
      · have eq : u.val=v.val := same
        by_cases rs : r=s
        · subst s
          cases Subtype.ext eq
          rfl
        exact False.elim (disjoint r s rs u.val ⟨u.property,eq.symm ▸ v.property⟩)
      · have eq : u.val=v.val := same
        exact False.elim (missed v.val v.property r (eq ▸ u.property))
      · have eq : u.val=v.val := same
        exact False.elim (missed u.val u.property s (eq.symm ▸ v.property))
      exact congrArg Sum.inr (Subtype.ext same)
    have cap := Fintype.card_le_of_injective send injective
    rwa [Fintype.card_sum,sumCard,Fintype.card_coe] at cap
  have full := slack ∅ (by simp)
  simp only [Finset.card_empty,Nat.add_zero] at full
  refine ⟨?_,fun U missed=>?_⟩
  · change (q+14)≤contacts Q b.val.val+contacts Q c.val.val+
        contacts Q (Q.vertex one)+contacts Q (Q.vertex two)
    omega
  have cap := slack U missed
  change U.card+(q+14)≤contacts Q b.val.val+contacts Q c.val.val+
    contacts Q (Q.vertex one)+contacts Q (Q.vertex two)
  omega

#print axioms cover
end Erdos556External.Odd28TriangleFanBudgetFar10
