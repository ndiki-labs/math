module
public meta import Lean.PrivateName
import all Odd36CrossCharge
import all Erdos556External.Even47DetourIncidence
import all OddDetourWitnessBounds

namespace Erdos556External.Odd34TriangleFourRecruit10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "odd75TriangleSixFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem pair_budget {V : Type u} {q : Nat} (G : SimpleGraph V)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (Q : Path G.Adj (q+1)) {x y : V} (edge : G.Adj x y)
    (k : Fin (q+1)) (miss : ¬G.Adj x (Q.vertex k) ∧ ¬G.Adj y (Q.vertex k)) :
    contacts Q x+contacts Q y≤q := by
  classical
  let A := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj x (Q.vertex j))
  let B := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj y (Q.vertex j))
  have disjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro j hx hy
    exact triangleFree x y (Q.vertex j) edge (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have above : A∪B ⊆ (Finset.univ : Finset (Fin (q+1))).erase k := by
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro same
    subst j
    rcases Finset.mem_union.mp hj with hx|hy
    · exact miss.1 (Finset.mem_filter.mp hx).2
    exact miss.2 (Finset.mem_filter.mp hy).2
  have card := Finset.card_le_card above
  rw [Finset.card_union_of_disjoint disjoint,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at card
  unfold contacts
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact card

theorem pair_bound {V : Type u} {q : Nat} (G : SimpleGraph V)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (Q : Path G.Adj (q+1)) {x y : V} (edge : G.Adj x y) :
    contacts Q x+contacts Q y≤q+1 := by
  classical
  let A := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj x (Q.vertex j))
  let B := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj y (Q.vertex j))
  have disjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro j hx hy
    exact triangleFree x y (Q.vertex j) edge (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have cap : (A∪B).card≤q+1 := by simpa using Finset.card_le_univ (A∪B)
  rw [Finset.card_union_of_disjoint disjoint] at cap
  unfold contacts
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact cap

theorem recruit {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q) (h : Nat) (room : h+3≤q) (limit : q≤4) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 2) := by
  classical
  let Z := Exterior P Q apart
  let T := liftOutside P Q apart
  let U := firstRows T h room
  let row (r : Fin 4) (z : Z) := G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  let index (r : Fin 4) : Fin (q+1) := ⟨h+r.val,by have t:=r.isLt;omega⟩
  let F (r : Fin 4) := contacts Q (Q.vertex (index r))
  change Nonempty (FourRowNonconsecutive.Witnesses row 2)
  by_contra absent
  have atRow {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have overlap (r s : Fin 4) (separate : r.val+1<s.val) : (S r∩S s).card≤1 := by
    by_contra! larger
    let C := {z : Z // z∈S r∩S s}
    have size : Fintype.card C=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨choice⟩ : Nonempty (Fin 2 ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using (show 2≤(S r∩S s).card by omega))
    apply absent
    refine ⟨⟨r,s,separate,fun i=>(choice i).val,fun _ _ same=>choice.injective (Subtype.ext same),?_,?_⟩⟩
    · intro i
      exact atRow (Finset.mem_inter.mp (choice i).property).1
    intro i
    exact atRow (Finset.mem_inter.mp (choice i).property).2
  have quiet (r s : Fin 4) (consecutive : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨one,two⟩ := Finset.mem_inter.mp member
    exact consecutive_disjoint G P Q apart noDetour h room r s consecutive z ⟨atRow one,atRow two⟩
  have cap01 := quiet 0 1 (by decide)
  have cap12 := quiet 1 2 (by decide)
  have cap23 := quiet 2 3 (by decide)
  have cap02 := overlap 0 2 (by decide)
  have cap03 := overlap 0 3 (by decide)
  have cap13 := overlap 1 3 (by decide)
  have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have domain : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  have rowCount (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)
  have total := four_split G minimum P Q apart U
  unfold fourSum at total
  dsimp only at total
  rw [exterior_rows G P Q apart U 0,exterior_rows G P Q apart U 1,
    exterior_rows G P Q apart U 2,exterior_rows G P Q apart U 3] at total
  change 4*δ≤_+(F 0+F 1+F 2+F 3)+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at total
  rw [rowCount 0,rowCount 1,rowCount 2,rowCount 3] at total
  let E := T.window (D:=3) ⟨h,by omega⟩
  have pBound : fourSum (fun r=>contacts P (U r).val)≤p+4 := by
    exact (odd75TriangleSixFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) noStandard
      (fun r=>(U r).val) id (fun _ _ eq=>eq) (fun _=>rfl)
  unfold fourSum at pBound
  dsimp only at pBound
  have size := split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at size
  have crossed : (S 0∩S 2).card+(S 1∩S 3).card≤1 := by
    by_cases first : 0<(S 0∩S 2).card
    · have empty : (S 1∩S 3).card=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y yp
        obtain ⟨x,xp⟩ := Finset.card_pos.mp first
        obtain ⟨x0,x2⟩ := Finset.mem_inter.mp xp
        obtain ⟨y1,y3⟩ := Finset.mem_inter.mp yp
        exact Odd36CrossCharge.no_crossed_pair G P Q apart noDetour h room x y
          (atRow x0).symm (atRow x2).symm (atRow y1).symm (atRow y3).symm
      omega
    omega
  have firstPair : F 0+F 1≤q+1 := by
    have paid := pair_bound G triangleFree Q (Q.step ⟨h,by omega⟩)
    simpa [F,index] using paid
  have otherPair : F 2+F 3≤q+1 := pair_bound G triangleFree Q (Q.step ⟨h+2,by omega⟩)
  have full : q+6≤F 0+F 1+F 2+F 3 := by omega
  have edge03 : G.Adj (Q.vertex (index 0)) (Q.vertex (index 3)) := by
    by_contra missing
    have ea : G.Adj (Q.vertex (index 0)) (Q.vertex (index 1)) := by
      simpa [index] using Q.step ⟨h,by omega⟩
    have eb : G.Adj (Q.vertex (index 1)) (Q.vertex (index 2)) := Q.step ⟨h+1,by omega⟩
    have no02 : ¬G.Adj (Q.vertex (index 2)) (Q.vertex (index 0)) :=
      triangleFree _ _ _ eb ea.symm
    have improved : F 2+F 3≤q :=
      pair_budget G triangleFree Q (Q.step ⟨h+2,by omega⟩) (index 0) ⟨no02,fun h=>missing h.symm⟩
    omega
  have no03 : (S 0∩S 3).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨one,two⟩ := Finset.mem_inter.mp member
    exact triangleFree _ _ _ edge03 (atRow one) (atRow two)
  omega

#print axioms recruit
end Erdos556External.Odd34TriangleFourRecruit10
