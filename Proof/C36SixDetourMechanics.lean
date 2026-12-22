module
public meta import Lean.PrivateName
import all C36SixDetourRecruit
import all CroppedUnorderedGapBudget

namespace Erdos556External.C36SixDetourMechanics

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u

macro "odd34SixIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

def HeavyExclusion : Prop :=
  ∀ {V : Type u} [Fintype V] {p δ h surplus : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+surplus≤4*δ → 5≤surplus → 34≤δ+surplus → 14≤p →
    (19≤p ∨ Fintype.card V+6≤4*δ) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j),
    ¬Extends P → ¬OutsideExtension P Q → ∀ (_ : h+3≤6),
    ∀ (b c : Exterior P Q apart), b≠c → ∀ i j : Fin 7,
    h ≤ i.val ∧ i.val+1 < j.val ∧ j.val ≤ h+3 →
    G.Adj (Q.vertex i) b.val.val → G.Adj (Q.vertex j) b.val.val →
    G.Adj (Q.vertex i) c.val.val → G.Adj (Q.vertex j) c.val.val →
    11<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩) → False

theorem extend {V : Type u} [Fintype V] {p δ surplus : Nat} (exclude : HeavyExclusion.{u}) (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 5≤surplus) (floor : 26≤δ) (stock : 34≤δ+surplus) (long : 14≤p) (roof : p≤33) (slack : 19≤p ∨ Fintype.card V+6≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 6
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,⟨fan⟩⟩ := C36SixDetourRecruit.recruit G minimum margin six long floor stock roof slack P Q apart noStandard noDetour
    let A := firstRows T h room
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)+(p+s+1)/5≤p+s+1 := by
      have cropped := CroppedUnorderedGapBudget.selected_injective G P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard w injective
      change (∑ r : Fin 4,contacts P (S.vertex (w r)).val)+(p+s+1)/5≤p+s+1 at cropped
      simp only [physical] at cropped
      rw [Odd36SixDetourScore.sum_four] at cropped
      change fourSum (fun r=>contacts P (B r).val)+(p+s+1)/5≤p+s+1 at cropped
      exact cropped
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    let first : Fin (q+1) := ⟨h+fan.first.val,by have := fan.first.isLt;omega⟩
    let last : Fin (q+1) := ⟨h+fan.last.val,by have := fan.last.isLt;omega⟩
    have gap : h ≤ first.val ∧ first.val+1 < last.val ∧ last.val ≤ h+3 := by
      have ends := fan.last.isLt
      have gap := fan.gap
      dsimp only [first,last]
      omega
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤11 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤11
      by_contra! heavy
      exact exclude G minimum margin six stock long slack P Q apart noStandard noDetour room b c
        (fun same=>distinct (congrArg Subtype.val same)) first last gap
        (fan.starts 0) (fan.ends 0) (fan.starts 1) (fan.ends 1) heavy
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      rcases slack with late|dense <;> omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.C36SixDetourMechanics
