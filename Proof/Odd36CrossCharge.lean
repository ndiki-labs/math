module
import all C64CrossFans

namespace Erdos556External.Odd36CrossCharge

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

theorem no_crossed_pair {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noDetour : ¬OutsideExtension P Q) (h : Nat) (room : h+3≤q)
    (x y : Exterior P Q apart)
    (xFirst : G.Adj x.val.val (Q.vertex ⟨h,by omega⟩))
    (xThird : G.Adj x.val.val (Q.vertex ⟨h+2,by omega⟩))
    (ySecond : G.Adj y.val.val (Q.vertex ⟨h+1,by omega⟩))
    (yFourth : G.Adj y.val.val (Q.vertex ⟨h+3,by omega⟩)) : False := by
  have diff : x.val≠y.val := by
    intro same
    have twins : x=y := Subtype.ext same
    subst y
    exact consecutive_disjoint G P Q apart noDetour h room 0 1 (by decide) x
      ⟨xFirst.symm,ySecond.symm⟩
  exact noDetour (C64CrossFans.extend (fun _ _ e=>e.symm) P Q apart h room x y diff
    xFirst xThird ySecond yFourth)

theorem recruit {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noDetour : ¬OutsideExtension P Q) (h : Nat) (room : h+3≤q)
    (large : let A := firstRows (liftOutside P Q apart) h room
      let row (r : Fin 4) (z : Exterior P Q apart) := G.Adj (A r).val z.val.val
      Fintype.card (Exterior P Q apart)+2 <
        Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 2) := by
  classical
  let Z := Exterior P Q apart
  let A := firstRows (liftOutside P Q apart) h room
  let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  have card (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)
  change Fintype.card Z+2 < Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
    Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} at large
  rw [card 0,card 1,card 2,card 3] at large
  change Nonempty (FourRowNonconsecutive.Witnesses row 2)
  by_contra absent
  have edgeAt {r : Fin 4} {z : Z} (mem : z∈S r) : row r z := (Finset.mem_filter.mp mem).2
  have cap (r s : Fin 4) (gap : r.val+1<s.val) : (S r∩S s).card≤1 := by
    by_contra! more
    let C := {z : Z // z∈S r∩S s}
    have size : Fintype.card C=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨assign⟩ : Nonempty (Fin 2 ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using (show 2≤(S r∩S s).card by omega))
    exact absent ⟨⟨r,s,gap,fun i=>(assign i).val,fun _ _ eq=>assign.injective (Subtype.ext eq),
      fun i=>edgeAt (Finset.mem_inter.mp (assign i).property).1,
      fun i=>edgeAt (Finset.mem_inter.mp (assign i).property).2⟩⟩
  have empty (r s : Fin 4) (gap : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z mem
    have both := Finset.mem_inter.mp mem
    exact consecutive_disjoint G P Q apart noDetour h room r s gap z ⟨edgeAt both.1,edgeAt both.2⟩
  have cross : (S 0∩S 2).card+(S 1∩S 3).card≤1 := by
    by_cases left : 0<(S 0∩S 2).card
    · have closed : (S 1∩S 3).card=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨x,hx⟩ := Finset.card_pos.mp left
        obtain ⟨hx0,hx2⟩ := Finset.mem_inter.mp hx
        obtain ⟨hy1,hy3⟩ := Finset.mem_inter.mp hy
        exact no_crossed_pair G P Q apart noDetour h room x y (edgeAt hx0).symm
          (edgeAt hx2).symm (edgeAt hy1).symm (edgeAt hy3).symm
      have one := cap 0 2 (by decide)
      omega
    have one := cap 1 3 (by decide)
    omega
  have p01 := empty 0 1 (by decide)
  have p12 := empty 1 2 (by decide)
  have p23 := empty 2 3 (by decide)
  have outer := cap 0 3 (by decide)
  have estimate := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have domain : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  omega

#print axioms no_crossed_pair
#print axioms recruit
end Erdos556External.Odd36CrossCharge
