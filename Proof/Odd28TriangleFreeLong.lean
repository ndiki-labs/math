module
public meta import Lean.PrivateName
import all OddReducedWindowBudget
import all Erdos556External.Even47DetourIncidence
import all Erdos556External.ExactLongDetours
import all Odd70TriangleFreeDetours

/-! Christian Hissibini, private. Common long-detour proof. Both
numerical inequalities concern the original graph order and degree.
The two paths and all actual exterior witnesses are recruited here. -/
namespace Erdos556External.Odd28TriangleFreeLong

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Even47DetourIncidence
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "exactLongFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExactLongDetours name.getId))

macro "trianglePairFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd70TriangleFreeDetours name.getId))

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (long : 7≤q) (bounds : ∃ a,4≤a ∧ a≤6 ∧
      3*(a-1)+(q+2)+OddReducedWindowBudget.limit p q+Fintype.card V<4*δ+p+2 ∧
      a*((p+5)/2)/2+a*((q+2)/2)+Fintype.card V<a*δ+p+q+2) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift : ¬Extends T := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    obtain ⟨a,low,high,firstMargin,secondMargin⟩ := bounds
    obtain ⟨h,room,budget⟩ := OddReducedWindowBudget.select G P Q apart noStandard long
    let W := firstRows T h room
    let row (r : Fin 4) (z : Z) := G.Adj (W r).val z.val.val
    have pBound : fourSum (fun r=>contacts P (W r).val)≤OddReducedWindowBudget.limit p q := budget
    have p01 := (trianglePairFact% Erdos556External.Odd70TriangleFreeDetours.pair_budget)
      G triangleFree Q (Q.step ⟨h,by omega⟩)
    have p23 := (trianglePairFact% Erdos556External.Odd70TriangleFreeDetours.pair_budget)
      G triangleFree Q (Q.step ⟨h+2,by omega⟩)
    have qBound : fourSum (fun r=>contacts Q (W r).val)≤2*(q+1) := by
      change contacts Q (W 0).val+contacts Q (W 1).val≤q+1 at p01
      change contacts Q (W 2).val+contacts Q (W 3).val≤q+1 at p23
      simp only [fourSum]
      omega
    have counted := four_split G minimum P Q apart W
    have order := split_order G P Q apart
    have many : Fintype.card Z+3*(a-1)<
        Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
      simp only [fourSum] at counted
      rw [exterior_rows G P Q apart W 0,exterior_rows G P Q apart W 1,
        exterior_rows G P Q apart W 2,exterior_rows G P Q apart W 3] at counted
      change _≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
      change Fintype.card V=p+q+2+Fintype.card Z at order
      simp only [fourSum] at pBound qBound
      omega
    obtain ⟨fan⟩ := FourRowNonconsecutive.recruit row a (by omega)
      (consecutive_disjoint G P Q apart noDetour h room) many
    let v (r : Fin a) := (fan.vertices r).val.val
    let CP (r : Fin a) := contacts P (v r)
    let CQ (r : Fin a) := contacts Q (v r)
    let CZ (r : Fin a) := outsideContacts T (fan.vertices r).val
    have distinct : Function.Injective v :=
      fun _ _ same=>fan.distinct (Subtype.ext (Subtype.ext same))
    have pPair (i j : Fin a) (different : i≠j) : CP i+CP j≤(p+5)/2 := by
      by_contra excess
      exact noStandard (CommonNeighborExtension.extend_through_common
        (fun _ _ edge=>edge.symm) (fun _ edge=>G.irrefl edge) P
        (v i) (v j) (W fan.first).val (fun same=>different (distinct same))
        (fan.vertices i).val.property (fan.vertices j).val.property (W fan.first).property
        (fan.starts i).symm (fan.starts j)
        (by change p+6≤2*(CP i+CP j);omega))
    have boundP := (exactLongFact% Erdos556External.ExactLongDetours.pair_average) low high CP pPair
    have qEach (r : Fin a) : CQ r≤(q+2)/2 := by
      have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        T noLift (fan.vertices r).val (fan.vertices r).property
      change 2*CQ r≤q+2 at sparse
      omega
    have boundQ : (∑ r : Fin a,CQ r)≤a*((q+2)/2) := by
      have count := Finset.sum_le_sum (fun r (_ : r∈(Finset.univ : Finset (Fin a)))=>qEach r)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using count
    have disjoint (i j : Fin a) (different : i≠j) (z : Z) :
        ¬(G.Adj (v i) z.val.val ∧ G.Adj (v j) z.val.val) := by
      rintro ⟨one,two⟩
      have gap := fan.gap
      have ki := fan.first.isLt
      have kj := fan.last.isLt
      exact noLift (CommonNeighborExtension.via_common (edge := outsideEdge P)
        (fun _ _ edge=>edge.symm) (fun _ edge=>G.irrefl edge) T
        (fan.vertices i).val (fan.vertices j).val z.val
        (fun same=>different (fan.distinct (Subtype.ext same)))
        (fan.vertices i).property (fan.vertices j).property z.property one two.symm
        ⟨h+fan.first.val,by omega⟩ ⟨h+fan.last.val,by omega⟩
        (by change h+fan.first.val+2≤h+fan.last.val;omega)
        (by change h+fan.last.val≤h+fan.first.val+3;omega)
        (fan.starts i).symm (fan.ends j).symm)
    have boundZ : (∑ r : Fin a,CZ r)≤Fintype.card Z := by
      let D := Σ r : Fin a,{z : Z // G.Adj (v r) z.val.val}
      let forget (u : D) : Z := u.2.val
      have injection : Function.Injective forget := by
        rintro ⟨i,x⟩ ⟨j,y⟩ same
        change x.val=y.val at same
        by_cases index : i=j
        · subst j
          have equal : x=y := Subtype.ext same
          cases equal
          rfl
        · exact False.elim (disjoint i j index x.val ⟨x.property,same.symm ▸ y.property⟩)
      have count := Fintype.card_le_of_injective forget injection
      have ident (r : Fin a) : CZ r=Fintype.card {z : Z // G.Adj (v r) z.val.val} :=
        (ShortWindowDetours.exterior_contacts G P Q apart (fan.vertices r).val).trans Nat.card_eq_fintype_card
      simp only [D,Fintype.card_sigma,ident] at count ⊢
      exact count
    have degrees (r : Fin a) : δ≤CP r+CQ r+CZ r := by
      change δ≤contacts P (v r)+contacts Q (v r)+outsideContacts T (fan.vertices r).val
      rw [←ShortWindowDetours.two_path_degree_split G P Q apart (fan.vertices r).val]
      exact minimum (v r)
    have all := Finset.sum_le_sum (fun r (_ : r∈(Finset.univ : Finset (Fin a)))=>degrees r)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Finset.sum_add_distrib] at all
    change Fintype.card V=p+q+2+Fintype.card Z at order
    omega
  · exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend

end Erdos556External.Odd28TriangleFreeLong
