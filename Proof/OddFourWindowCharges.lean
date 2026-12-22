module
import all OddWindowChord

namespace Erdos556External.OddFourWindowCharges
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
universe u

private def missingRight (a b c : Bool) (r : Fin 4) (k : Fin 5) : Prop :=
  k.val=r.val ∨
  (a=true ∧ ((r=1 ∧ k=3) ∨ (r=3 ∧ k=1))) ∨
  (b=true ∧ r=1 ∧ k=4) ∨
  (c=true ∧ ((r=0 ∧ k=2) ∨ (r=2 ∧ (k=0 ∨ k=4))))

private def missingLeft (a b c : Bool) (r : Fin 4) (k : Fin 5) : Prop :=
  k.val=r.val+1 ∨
  (a=true ∧ ((r=1 ∧ (k=0 ∨ k=4)) ∨ (r=3 ∧ k=2))) ∨
  (b=true ∧ r=2 ∧ k=0) ∨
  (c=true ∧ ((r=0 ∧ k=3) ∨ (r=2 ∧ k=1)))

private instance (a b c : Bool) (r : Fin 4) (k : Fin 5) : Decidable (missingRight a b c r k) := by
  unfold missingRight
  infer_instance

private instance (a b c : Bool) (r : Fin 4) (k : Fin 5) : Decidable (missingLeft a b c r k) := by
  unfold missingLeft
  infer_instance

private def sizeRight (a b c : Bool) (r : Fin 4) : Nat :=
  ((Finset.univ : Finset (Fin 5)).filter (missingRight a b c r)).card

private def sizeLeft (a b c : Bool) (r : Fin 4) : Nat :=
  ((Finset.univ : Finset (Fin 5)).filter (missingLeft a b c r)).card

private theorem rightSizes (a b c : Bool) :
    sizeRight a b c 0 + sizeRight a b c 1 + sizeRight a b c 2 + sizeRight a b c 3 =
      4+(if a then 2 else 0)+(if b then 1 else 0)+(if c then 3 else 0) := by
  have exactSizes : ∀ a b c : Bool, sizeRight a b c 0+sizeRight a b c 1+
    sizeRight a b c 2+sizeRight a b c 3=
      4+(if a then 2 else 0)+(if b then 1 else 0)+(if c then 3 else 0) := by decide +kernel
  exact exactSizes a b c

private theorem leftSizes (a b c : Bool) :
    sizeLeft a b c 0 + sizeLeft a b c 1 + sizeLeft a b c 2 + sizeLeft a b c 3 =
      4+(if a then 3 else 0)+(if b then 1 else 0)+(if c then 2 else 0) := by
  have exactSizes : ∀ a b c : Bool, sizeLeft a b c 0+sizeLeft a b c 1+
    sizeLeft a b c 2+sizeLeft a b c 3=
      4+(if a then 3 else 0)+(if b then 1 else 0)+(if c then 2 else 0) := by decide +kernel
  exact exactSizes a b c

private theorem contacts_add_missing {V : Type u} {edge : V → V → Prop} {q : Nat}
    (Q : Path edge (q+1)) (x : V) (offset : Fin 5 ↪ Fin (q+1))
    (bad : Fin 5 → Prop) [DecidablePred bad]
    (miss : ∀ k,bad k → ¬edge x (Q.vertex (offset k))) :
    contacts Q x+((Finset.univ : Finset (Fin 5)).filter bad).card≤q+1 := by
  classical
  let actual := (Finset.univ : Finset (Fin (q+1))).filter (fun k=>edge x (Q.vertex k))
  let blocked := ((Finset.univ : Finset (Fin 5)).filter bad).map offset
  have disjoint : Disjoint actual blocked := by
    apply Finset.disjoint_left.mpr
    intro v neighbour omission
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp omission
    exact miss k (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp neighbour).2
  have count := Finset.card_le_univ (actual∪blocked)
  rw [Finset.card_union_of_disjoint disjoint,Fintype.card_fin] at count
  simpa only [actual,blocked,Finset.card_map,contacts,Fintype.card_subtype] using count

theorem recruit {V : Type u} [Fintype V] {p q a : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noDetour : ¬OutsideExtension P Q) (qLong : 4 ≤ q) (atLeast : 2 ≤ a)
    (h : Nat) (room : h+3 ≤ q)
    (budget : let W:=firstRows (liftOutside P Q apart) h room
      let row (r : Fin 4) (z : Exterior P Q apart) := G.Adj (W r).val z.val.val
      Fintype.card (Exterior P Q apart)+4*q+3*(a-1) <
        fourSum (fun r=>contacts Q (W r).val)+
        (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z})+3) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) a) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let W := firstRows T h room
  let row (r : Fin 4) (z : Z) := G.Adj (W r).val z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  have rowCard (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)
  change Fintype.card Z+4*q+3*(a-1) <
    fourSum (fun r=>contacts Q (W r).val)+
      (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z})+3 at budget
  rw [rowCard 0,rowCard 1,rowCard 2,rowCard 3] at budget
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
  have forward (i j : Fin 4) (ordered : i.val<j.val) (tail : h+j.val<q)
      (v : Z) (one : row i v) (two : row j v) :
      ¬G.Adj (Q.vertex ⟨h+i.val+1,by omega⟩) (Q.vertex ⟨h+j.val+1,by omega⟩) := by
    intro chord
    exact noLift (OddWindowChord.extend_right (fun _ _ e=>e.symm) T
      (i:=h+i.val) (j:=h+j.val) (by omega) (by omega)
      v.val v.property one two.symm chord)
  have backwards (i j : Fin 4) (ordered : i.val<j.val) (before : 1 ≤ h+i.val)
      (v : Z) (one : row i v) (two : row j v) :
      ¬G.Adj (Q.vertex ⟨h+i.val-1,by have hi:=i.isLt;omega⟩)
        (Q.vertex ⟨h+j.val-1,by have hi:=j.isLt;omega⟩) := by
    intro chord
    exact noLift (OddWindowChord.extend_left (fun _ _ e=>e.symm) T
      (i:=h+i.val) (j:=h+j.val) (by omega) (by have hj:=j.isLt;omega) (by omega)
      v.val v.property one two.symm chord)
  have edgeAt {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have quiet (r s : Fin 4) (step : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    obtain ⟨l,k⟩ := Finset.mem_inter.mp member
    exact consecutive_disjoint G P Q apart noDetour h room r s step v ⟨edgeAt l,edgeAt k⟩
  have z01 := quiet 0 1 (by decide)
  have z12 := quiet 1 2 (by decide)
  have z23 := quiet 2 3 (by decide)
  let A := (S 0∩S 2).card
  let B := (S 0∩S 3).card
  let C := (S 1∩S 3).card
  let hasA := decide (0<A)
  let hasB := decide (0<B)
  let hasC := decide (0<C)
  have witness (r s : Fin 4) (some : 0<(S r∩S s).card) : ∃ z : Z,row r z ∧ row s z := by
    obtain ⟨z,member⟩:=Finset.card_pos.mp some
    obtain ⟨l,k⟩:=Finset.mem_inter.mp member
    exact ⟨z,edgeAt l,edgeAt k⟩
  have packing (r s : Fin 4) (sep : r.val+1<s.val) (fits : a≤(S r∩S s).card) :
      Nonempty (FourRowNonconsecutive.Witnesses row a) := by
    let M := {v : Z // v∈S r∩S s}
    have size : Fintype.card M=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨choose⟩ : Nonempty (Fin a ↪ M) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using fits)
    refine ⟨⟨r,s,sep,fun i=>(choose i).val,fun _ _ same=>choose.injective (Subtype.ext same),?_,?_⟩⟩
    · intro i
      exact edgeAt (Finset.mem_inter.mp (choose i).property).1
    intro i
    exact edgeAt (Finset.mem_inter.mp (choose i).property).2
  change Nonempty (FourRowNonconsecutive.Witnesses row a)
  by_contra absent
  have capA : A≤a-1 := by
    by_contra! large
    exact absent (packing 0 2 (by decide) (by omega))
  have capB : B≤a-1 := by
    by_contra! large
    exact absent (packing 0 3 (by decide) (by omega))
  have capC : C≤a-1 := by
    by_contra! large
    exact absent (packing 1 3 (by decide) (by omega))
  have union := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have universeBound : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  change (S 0).card+(S 1).card+(S 2).card+(S 3).card ≤
    (((S 0∪S 1)∪S 2)∪S 3).card+(S 0∩S 1).card+A+B+
      (S 1∩S 2).card+C+(S 2∩S 3).card at union
  have useA (valid : hasA=true) : ∃ z : Z,row 0 z ∧ row 2 z :=
    witness 0 2 (of_decide_eq_true valid)
  have useB (valid : hasB=true) : ∃ z : Z,row 0 z ∧ row 3 z :=
    witness 0 3 (of_decide_eq_true valid)
  have useC (valid : hasC=true) : ∃ z : Z,row 1 z ∧ row 3 z :=
    witness 1 3 (of_decide_eq_true valid)
  have estimate (aWeight bWeight cWeight : Nat) (weights : aWeight+bWeight+cWeight=3)
      (wa : aWeight≤a-1) (wb : bWeight≤a-1) (wc : cWeight≤a-1) :
      A+B+C+3 ≤ 3*(a-1)+(if hasA then aWeight else 0)+
        (if hasB then bWeight else 0)+(if hasC then cWeight else 0) := by
    have countA : A+aWeight≤a-1+(if hasA then aWeight else 0) := by
      by_cases first : 0<A
      · have flag : hasA=true := decide_eq_true first
        rw [flag]
        simp only [Bool.true_eq,ite_true]
        omega
      have flag : hasA=false := decide_eq_false first
      rw [flag]
      simp only [Bool.false_eq_true,ite_false]
      omega
    have countB : B+bWeight≤a-1+(if hasB then bWeight else 0) := by
      by_cases first : 0<B
      · have flag : hasB=true := decide_eq_true first
        rw [flag]
        simp only [Bool.true_eq,ite_true]
        omega
      have flag : hasB=false := decide_eq_false first
      rw [flag]
      simp only [Bool.false_eq_true,ite_false]
      omega
    have countC : C+cWeight≤a-1+(if hasC then cWeight else 0) := by
      by_cases first : 0<C
      · have flag : hasC=true := decide_eq_true first
        rw [flag]
        simp only [Bool.true_eq,ite_true]
        omega
      have flag : hasC=false := decide_eq_false first
      rw [flag]
      simp only [Bool.false_eq_true,ite_false]
      omega
    omega
  by_cases atRight : h+4≤q
  · let embed : Fin 5 ↪ Fin (q+1) :=
      ⟨fun r=>⟨h+r.val,by have ht:=r.isLt;omega⟩,
        fun a b eq=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
    have exclude (r : Fin 4) (k : Fin 5) (miss : missingRight hasA hasB hasC r k) :
        ¬G.Adj (W r).val (Q.vertex (embed k)) := by
      unfold missingRight at miss
      rcases miss with same|⟨flag,order|order⟩|⟨flag,rfl,rfl⟩|⟨flag,order|order⟩
      · have eq : (W r).val=Q.vertex (embed k) := congrArg Q.vertex (Fin.ext (by
          change h+r.val=h+k.val
          omega))
        rw [eq]
        exact fun edge=>G.irrefl edge
      · rcases order with ⟨rfl,rfl⟩
        obtain ⟨v,x,y⟩:=useA flag
        exact forward 0 2 (by decide) (by omega) v x y
      · rcases order with ⟨rfl,rfl⟩
        obtain ⟨v,x,y⟩:=useA flag
        exact fun e=>forward 0 2 (by decide) (by omega) v x y e.symm
      · obtain ⟨v,x,y⟩:=useB flag
        exact forward 0 3 (by decide) (by omega) v x y
      · rcases order with ⟨rfl,rfl⟩
        obtain ⟨v,x,y⟩:=useC flag
        have missing := backwards 1 3 (by decide) (by omega) v x y
        have one : h+1-1=h := by omega
        have two : h+3-1=h+2 := by omega
        intro edge
        change G.Adj (Q.vertex ⟨h,by omega⟩) (Q.vertex ⟨h+2,by omega⟩) at edge
        change ¬G.Adj (Q.vertex ⟨h+1-1,by omega⟩) (Q.vertex ⟨h+3-1,by omega⟩) at missing
        apply missing
        simpa only [one,two] using edge
      obtain ⟨v,x,y⟩:=useC flag
      rcases order with ⟨rfl,rfl|rfl⟩
      · have missing := backwards 1 3 (by decide) (by omega) v x y
        have one : h+1-1=h := by omega
        have two : h+3-1=h+2 := by omega
        have physical (e : G.Adj (W 2).val (Q.vertex (embed 0))) :
            G.Adj (Q.vertex ⟨h+1-1,by omega⟩) (Q.vertex ⟨h+3-1,by omega⟩) := by
          change G.Adj (Q.vertex ⟨h+2,by omega⟩) (Q.vertex ⟨h,by omega⟩) at e
          simpa only [one,two] using e.symm
        exact fun e=>missing (physical e)
      exact forward 1 3 (by decide) (by omega) v x y
    have rowPaid (r : Fin 4) : contacts Q (W r).val+sizeRight hasA hasB hasC r≤q+1 :=
      contacts_add_missing Q (W r).val embed (missingRight hasA hasB hasC r) (exclude r)
    have q0 := rowPaid 0
    have q1 := rowPaid 1
    have q2 := rowPaid 2
    have q3 := rowPaid 3
    have sizes := rightSizes hasA hasB hasC
    have charges := estimate 1 1 1 (by decide) (by omega) (by omega) (by omega)
    have flagA : (if hasA then 1 else 0)≤(if hasA then 2 else 0) := by cases hasA <;> decide
    have flagC : (if hasC then 1 else 0)≤(if hasC then 3 else 0) := by cases hasC <;> decide
    simp only [fourSum] at budget
    omega
  have atLeft : 1≤h := by omega
  let embed : Fin 5 ↪ Fin (q+1) :=
    ⟨fun r=>⟨h-1+r.val,by have ht:=r.isLt;omega⟩,
      fun a b eq=>Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩
  have exclude (r : Fin 4) (k : Fin 5) (miss : missingLeft hasA hasB hasC r k) :
      ¬G.Adj (W r).val (Q.vertex (embed k)) := by
    unfold missingLeft at miss
    rcases miss with same|⟨flag,order|order⟩|⟨flag,rfl,rfl⟩|⟨flag,order|order⟩
    · have eq : (W r).val=Q.vertex (embed k) := congrArg Q.vertex (Fin.ext (by
        change h+r.val=h-1+k.val
        omega))
      rw [eq]
      exact fun edge=>G.irrefl edge
    · obtain ⟨v,x,y⟩:=useA flag
      rcases order with ⟨rfl,rfl|rfl⟩
      · have miss := backwards 0 2 (by decide) (by omega) v x y
        have physical (e : G.Adj (W 1).val (Q.vertex (embed 0))) :
            G.Adj (Q.vertex ⟨h+0-1,by omega⟩) (Q.vertex ⟨h+2-1,by omega⟩) := by
          have eq : h+2-1=h+1 := by omega
          change G.Adj (Q.vertex ⟨h+1,by omega⟩) (Q.vertex ⟨h-1,by omega⟩) at e
          simpa only [Nat.add_zero,eq] using e.symm
        exact fun e=>miss (physical e)
      have miss := forward 0 2 (by decide) (by omega) v x y
      have physical (e : G.Adj (W 1).val (Q.vertex (embed 4))) :
          G.Adj (Q.vertex ⟨h+0+1,by omega⟩) (Q.vertex ⟨h+2+1,by omega⟩) := by
        have eq : h-1+4=h+3 := by omega
        change G.Adj (Q.vertex ⟨h+1,by omega⟩) (Q.vertex ⟨h-1+4,by omega⟩) at e
        simpa only [eq,Nat.add_zero] using e
      exact fun e=>miss (physical e)
    · rcases order with ⟨rfl,rfl⟩
      obtain ⟨v,x,y⟩:=useA flag
      have miss := forward 0 2 (by decide) (by omega) v x y
      have physical (e : G.Adj (W 3).val (Q.vertex (embed 2))) :
          G.Adj (Q.vertex ⟨h+0+1,by omega⟩) (Q.vertex ⟨h+2+1,by omega⟩) := by
        have eq : h-1+2=h+1 := by omega
        change G.Adj (Q.vertex ⟨h+3,by omega⟩) (Q.vertex ⟨h-1+2,by omega⟩) at e
        simpa only [eq,Nat.add_zero] using e.symm
      exact fun e=>miss (physical e)
    · obtain ⟨v,x,y⟩:=useB flag
      have miss := backwards 0 3 (by decide) (by omega) v x y
      have physical (e : G.Adj (W 2).val (Q.vertex (embed 0))) :
          G.Adj (Q.vertex ⟨h+0-1,by omega⟩) (Q.vertex ⟨h+3-1,by omega⟩) := by
        have eq : h+3-1=h+2 := by omega
        change G.Adj (Q.vertex ⟨h+2,by omega⟩) (Q.vertex ⟨h-1,by omega⟩) at e
        simpa only [Nat.add_zero,eq] using e.symm
      exact fun e=>miss (physical e)
    · rcases order with ⟨rfl,rfl⟩
      obtain ⟨v,x,y⟩:=useC flag
      have miss := backwards 1 3 (by decide) (by omega) v x y
      have physical (e : G.Adj (W 0).val (Q.vertex (embed 3))) :
          G.Adj (Q.vertex ⟨h+1-1,by omega⟩) (Q.vertex ⟨h+3-1,by omega⟩) := by
        have eq0 : h+1-1=h := by omega
        have eq1 : h+3-1=h+2 := by omega
        have eq2 : h-1+3=h+2 := by omega
        change G.Adj (Q.vertex ⟨h,by omega⟩) (Q.vertex ⟨h-1+3,by omega⟩) at e
        simpa only [eq0,eq1,eq2] using e
      exact fun e=>miss (physical e)
    rcases order with ⟨rfl,rfl⟩
    obtain ⟨v,x,y⟩:=useC flag
    have miss := backwards 1 3 (by decide) (by omega) v x y
    have physical (e : G.Adj (W 2).val (Q.vertex (embed 1))) :
        G.Adj (Q.vertex ⟨h+1-1,by omega⟩) (Q.vertex ⟨h+3-1,by omega⟩) := by
      have eq0 : h+1-1=h := by omega
      have eq1 : h+3-1=h+2 := by omega
      have eq2 : h-1+1=h := by omega
      change G.Adj (Q.vertex ⟨h+2,by omega⟩) (Q.vertex ⟨h-1+1,by omega⟩) at e
      simpa only [eq0,eq1,eq2] using e.symm
    exact fun e=>miss (physical e)
  have rowPaid (r : Fin 4) : contacts Q (W r).val+sizeLeft hasA hasB hasC r≤q+1 :=
    contacts_add_missing Q (W r).val embed (missingLeft hasA hasB hasC r) (exclude r)
  have q0 := rowPaid 0
  have q1 := rowPaid 1
  have q2 := rowPaid 2
  have q3 := rowPaid 3
  have sizes := leftSizes hasA hasB hasC
  have charges := estimate 1 1 1 (by decide) (by omega) (by omega) (by omega)
  have flagA : (if hasA then 1 else 0)≤(if hasA then 3 else 0) := by cases hasA <;> decide
  have flagC : (if hasC then 1 else 0)≤(if hasC then 2 else 0) := by cases hasC <;> decide
  simp only [fourSum] at budget
  omega

#print axioms recruit
end Erdos556External.OddFourWindowCharges
