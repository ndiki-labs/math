module
public meta import Lean.PrivateName
import all WeightedMissingGeometry
import all FourRowSparseFans

namespace Erdos556External.OddWeightedSparseRecruitment
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open WeightedMissingData
open scoped Classical
set_option autoImplicit false
universe u

macro "weightedFourLedger%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension
    `Erdos556External.TwoPathExtension.four_sets_bound))

set_option maxHeartbeats 1200000 in
theorem recruit {V : Type u} [Fintype V] {p q a : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noDetour : ¬OutsideExtension P Q) (qLong : 7≤q) (wide : 4≤a)
    (h : Nat) (room : h+3≤q)
    (budget : let W := firstRows (liftOutside P Q apart) h room
      let row (r : Fin 4) (z : Exterior P Q apart) := G.Adj (W r).val z.val.val
      Fintype.card (Exterior P Q apart)+4*q+2*(a-1)<
        fourSum (fun r=>contacts Q (W r).val)+
        (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z})+6) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) a) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let W := firstRows T h room
  let row (r : Fin 4) (z : Z) := G.Adj (W r).val z.val.val
  let S (r : Fin 4) : Finset Z := Finset.univ.filter (row r)
  have size (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    Fintype.card_of_subtype _ (by simp [S])
  change Fintype.card Z+4*q+2*(a-1)<
    fourSum (fun r=>contacts Q (W r).val)+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z})+6 at budget
  rw [size 0,size 1,size 2,size 3] at budget
  have member {r : Fin 4} {z : Z} (mem : z∈S r) : row r z := (Finset.mem_filter.mp mem).2
  have adjacent (r s : Fin 4) (near : r.val+1=s.val) (z : Z) :
      ¬(row r z ∧ row s z) :=
    consecutive_disjoint G P Q apart noDetour h room r s near z
  have disjoint (r s : Fin 4) (near : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hit
    obtain ⟨x,y⟩ := Finset.mem_inter.mp hit
    exact adjacent r s near z ⟨member x,member y⟩
  let A := (S 0∩S 2).card
  let B := (S 0∩S 3).card
  let C := (S 1∩S 3).card
  have recruitPair (r s : Fin 4) (far : r.val+1<s.val) (big : a≤(S r∩S s).card) :
      Nonempty (FourRowNonconsecutive.Witnesses row a) := by
    let Pool := {z : Z // z∈S r∩S s}
    have whole : Fintype.card Pool=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨chosen⟩ : Nonempty (Fin a ↪ Pool) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,whole] using big)
    exact ⟨⟨r,s,far,fun i=>(chosen i).val,fun _ _ eq=>chosen.injective (Subtype.ext eq),
      fun i=>member (Finset.mem_inter.mp (chosen i).property).1,
      fun i=>member (Finset.mem_inter.mp (chosen i).property).2⟩⟩
  change Nonempty (FourRowNonconsecutive.Witnesses row a)
  by_contra noFan
  have capA : A≤a-1 := by by_contra! bad; exact noFan (recruitPair 0 2 (by decide) (by omega))
  have capB : B≤a-1 := by by_contra! bad; exact noFan (recruitPair 0 3 (by decide) (by omega))
  have capC : C≤a-1 := by by_contra! bad; exact noFan (recruitPair 1 3 (by decide) (by omega))
  have witness (r s : Fin 4) (on : 0<(S r∩S s).card) : ∃ z : Z,row r z ∧ row s z := by
    obtain ⟨z,hit⟩ := Finset.card_pos.mp on
    obtain ⟨one,two⟩ := Finset.mem_inter.mp hit
    exact ⟨z,member one,member two⟩
  have noncross : ¬(0<A ∧ 0<C) := by
    rintro ⟨yes,no⟩
    obtain ⟨x,x0,x2⟩ := witness 0 2 yes
    obtain ⟨y,y1,y3⟩ := witness 1 3 no
    exact Odd36CrossCharge.no_crossed_pair G P Q apart noDetour h room x y
      x0.symm x2.symm y1.symm y3.symm
  have z01 := disjoint 0 1 (by decide)
  have z12 := disjoint 1 2 (by decide)
  have z23 := disjoint 2 3 (by decide)
  have union := weightedFourLedger% (S 0) (S 1) (S 2) (S 3)
  have all := Finset.card_le_univ (((S 0∪S 1)∪S 2)∪S 3)
  change (S 0).card+(S 1).card+(S 2).card+(S 3).card≤
    (((S 0∪S 1)∪S 2)∪S 3).card+(S 0∩S 1).card+A+B+(S 1∩S 2).card+C+(S 2∩S 3).card at union
  have exteriorBound : (S 0).card+(S 1).card+(S 2).card+(S 3).card≤Fintype.card Z+A+B+C := by omega
  let start := h-4
  have located : start+7≤q := by dsimp [start];omega
  let h' : Fin 5 := ⟨h-start,by dsimp [start];omega⟩
  have restored : start+h'.val=h := by dsimp [h',start];omega
  have shift (r : Fin 4) :
      Q.vertex ⟨start+h'.val+r.val,by have b:=h'.isLt;have c:=r.isLt;omega⟩=(W r).val := by
    change Q.vertex ⟨start+h'.val+r.val,_⟩=Q.vertex ⟨h+r.val,_⟩
    exact congrArg Q.vertex (Fin.ext (by simp only [Fin.val_mk,restored]))
  have pay (kind : Kind) (extraV : Fin (count kind)→Z) (one : Function.Injective extraV)
      (links : ∀ i,row (port kind i).1 (extraV i) ∧ row (port kind i).2 (extraV i)) :
      fourSum (fun r=>contacts Q (W r).val)+need kind≤4*q := by
    have gain := WeightedMissingGeometry.budget G P Q apart noDetour start located h' kind extraV one
      (fun i=>by simpa only [shift] using links i)
    simpa only [shift] using gain
  have ordinaryCap : fourSum (fun r=>contacts Q (W r).val)≤4*q := by
    have cap (r : Fin 4) : contacts Q (W r).val≤q :=
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q ⟨h+r.val,by have := r.isLt;omega⟩
    unfold fourSum
    dsimp only
    have c0:=cap 0
    have c1:=cap 1
    have c2:=cap 2
    have c3:=cap 3
    omega
  by_cases hasA : 0<A
  · have noC : C=0 := by by_contra! yes; exact noncross ⟨hasA,by omega⟩
    obtain ⟨x,x0,x2⟩ := witness 0 2 hasA
    by_cases hasB : 0<B
    · obtain ⟨y,y0,y3⟩ := witness 0 3 hasB
      have diff : x≠y := fun same=>adjacent 2 3 (by decide) x ⟨x2,same.symm ▸ y3⟩
      let both (i : Fin 2) := if i=0 then x else y
      have unique : Function.Injective both := by
        intro i j eq
        fin_cases i <;> fin_cases j <;> simp_all [both]
      have bill := pay .firstOuter both unique (by
        intro i
        fin_cases i
        · exact ⟨x0,x2⟩
        exact ⟨y0,y3⟩)
      change fourSum (fun r=>contacts Q (W r).val)+6≤4*q at bill
      omega
    have bill := pay .first (fun _=>x) (fun i j _=>by fin_cases i <;> fin_cases j <;> rfl) (by
      intro i
      fin_cases i
      exact ⟨x0,x2⟩)
    change fourSum (fun r=>contacts Q (W r).val)+3≤4*q at bill
    omega
  by_cases hasC : 0<C
  · obtain ⟨y,y1,y3⟩ := witness 1 3 hasC
    by_cases hasB : 0<B
    · obtain ⟨x,x0,x3⟩ := witness 0 3 hasB
      have diff : x≠y := fun same=>adjacent 0 1 (by decide) x ⟨x0,same.symm ▸ y1⟩
      let both (i : Fin 2) := if i=0 then x else y
      have unique : Function.Injective both := by
        intro i j eq
        fin_cases i <;> fin_cases j <;> simp_all [both]
      have bill := pay .outerLast both unique (by
        intro i
        fin_cases i
        · exact ⟨x0,x3⟩
        exact ⟨y1,y3⟩)
      change fourSum (fun r=>contacts Q (W r).val)+6≤4*q at bill
      omega
    have bill := pay .last (fun _=>y) (fun i j _=>by fin_cases i <;> fin_cases j <;> rfl) (by
      intro i
      fin_cases i
      exact ⟨y1,y3⟩)
    change fourSum (fun r=>contacts Q (W r).val)+3≤4*q at bill
    omega
  by_cases hasB : 0<B
  · obtain ⟨x,x0,x3⟩ := witness 0 3 hasB
    have bill := pay .outer (fun _=>x) (fun i j _=>by fin_cases i <;> fin_cases j <;> rfl) (by
      intro i
      fin_cases i
      exact ⟨x0,x3⟩)
    change fourSum (fun r=>contacts Q (W r).val)+3≤4*q at bill
    omega
  omega

#print axioms recruit
end Erdos556External.OddWeightedSparseRecruitment
