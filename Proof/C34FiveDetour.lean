module
public meta import Lean.PrivateName
import all CroppedUnorderedGapBudget
import all Erdos556External.Even47DetourIncidence
import all Odd39FiveDetour
import all C34FiveDetourRecruit
import all C34FiveHeavyExclusion
import all OddFourWindowCharges

/-! Private Erdős #556 collaboration under Christian Hissibini.
The ordinary five-edge exterior detour at surplus six. -/
namespace Erdos556External.C34FiveDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c38FiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "c38FivePrior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour name.getId))

theorem extend {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 5≤surplus) (floor : 24≤δ) (stock : 30≤δ+surplus) (long : 14≤p) (roof : p≤31) (slack : 16≤p ∨ Fintype.card V+6≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 5
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,⟨fan⟩⟩ := C34FiveDetourRecruit.recruit G minimum margin six long floor stock roof slack P Q apart noStandard noDetour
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
      have paid := CroppedUnorderedGapBudget.selected_injective G P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard w injective
      have same (a : Fin 4) : (forgetOutside P S).vertex (w a)=(B a).val :=
        congrArg Subtype.val (physical a)
      have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
      simp only [same] at paid
      rw [full] at paid
      simp [Finset.sum_insert,←Nat.add_assoc] at paid
      have saving : s-1≤(p+s+1)/5 := by omega
      change fourSum (fun r=>contacts P (B r).val)+(p+s+1)/5≤p+s+1 at paid
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤q+2 at sparseB
    change 2*contacts Q c.val.val≤q+2 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    have stronger : fourSum (fun r=>contacts Q (B r).val)≤9 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤9
      by_contra! excess
      let i : Fin 6 := ⟨h+fan.first.val,by have := fan.first.isLt;omega⟩
      let j : Fin 6 := ⟨h+fan.last.val,by have := fan.last.isLt;omega⟩
      have gap := fan.gap
      have firstRange := fan.first.isLt
      have lastRange := fan.last.isLt
      have pair : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3 := by
        dsimp [i,j]
        omega
      exact C34FiveHeavyExclusion.exclude G minimum margin six stock long slack P Q apart noStandard noDetour room b c
        (fun eq=>distinct (congrArg Subtype.val eq)) i j pair
        (fan.starts 0) (fan.ends 0) (fan.starts 1) (fan.ends 1) (by omega) (by omega) excess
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
      unfold fourSum at budgetB stronger
      dsimp only at budgetB stronger
      dsimp only [q] at order
      rcases slack with h|h <;> omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#print axioms extend
end Erdos556External.C34FiveDetour
