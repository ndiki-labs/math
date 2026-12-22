module
import all Erdos556External.BipartiteMaximumPathPacking
import Mathlib.Tactic.FinCases

/-! Christian Hissibini. GRS Lemma 3, the residue and property (A).
The replacements retain actual simple paths and global disjointness. -/
namespace Erdos556External.BipartitePackingResidue

open SimpleGraph Erdos556.OddWindows BipartiteMaximumPathPacking
set_option autoImplicit false
universe u

abbrev first {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side) : V :=
  P.path.vertex ⟨0,by have := P.positive;omega⟩

abbrev last {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side) : V :=
  P.path.vertex ⟨2*P.pairs-1,by have := P.positive;omega⟩

theorem first_part {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side) :
    side (first P)=false := by simpa [first] using P.phase ⟨0,by have := P.positive;omega⟩

theorem last_part {V : Type u} {G : SimpleGraph V} {side : V → Bool} (P : PairedPath G side) :
    side (last P)=true := by
  have parity : (2*P.pairs-1)%2=1 := by have := P.positive;omega
  simpa [last,parity] using P.phase ⟨2*P.pairs-1,by have := P.positive;omega⟩

private def oneEdge {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    {x y : V} (X : side x=false) (Y : side y=true) (edge : G.Adj x y) :
    PairedPath G side where
  pairs := 1
  positive := by decide
  path :=
    { vertex := fun i => if i.val=0 then x else y
      injective := by
        intro a b same
        have different : x≠y := edge.ne
        fin_cases a <;> fin_cases b <;> simp_all
      step := by
        intro i
        fin_cases i
        simpa using edge }
  phase := by
    intro i
    fin_cases i <;> simp_all

private theorem oneEdge_support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    {x y : V} (X : side x=false) (Y : side y=true) (edge : G.Adj x y) :
    (oneEdge X Y edge).support=[x,y] := by
  simp [PairedPath.support,oneEdge,List.ofFn_succ]

/-- The uncovered vertices of a maximum packing induce no edge. -/
theorem residue_independent {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (best : Best G side)
    {x y : V} (xNew : x∉supports best.current.paths) (yNew : y∉supports best.current.paths) :
    ¬G.Adj x y := by
  intro edge
  have possible : ∃ a b : V,side a=false ∧ side b=true ∧ G.Adj a b ∧
      a∉supports best.current.paths ∧ b∉supports best.current.paths := by
    cases hx : side x <;> cases hy : side y
    · exact False.elim (proper x y edge (hx.trans hy.symm))
    · exact ⟨x,y,hx,hy,edge,xNew,yNew⟩
    · exact ⟨y,x,hy,hx,edge.symm,yNew,xNew⟩
    · exact False.elim (proper x y edge (hx.trans hy.symm))
  obtain ⟨a,b,ha,hb,ab,aNew,bNew⟩ := possible
  let extended : Packing G side :=
    ⟨oneEdge ha hb ab::best.current.paths,by
      change ((oneEdge ha hb ab).support++supports best.current.paths).Nodup
      rw [oneEdge_support]
      exact List.nodup_cons.2
        ⟨by
          change a∉b::supports best.current.paths
          exact fun h => (List.mem_cons.1 h).elim ab.ne aNew,
          List.nodup_cons.2 ⟨bNew,best.current.disjoint⟩⟩⟩
  have cap := best.covering extended
  change 1+best.current.total≤best.current.total at cap
  omega

private def growVertex {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (x y : V) (i : Fin (2*(P.pairs+1))) : V :=
  if zero : i.val=0 then x else if endOfPath : i.val=2*P.pairs+1 then y
  else P.path.vertex ⟨2*P.pairs-i.val,by have := P.positive;omega⟩

private def growBoth {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) {x y : V} (X : side x=false) (Y : side y=true)
    (freshX : x∉P.support) (freshY : y∉P.support)
    (left : G.Adj x (last P)) (right : G.Adj (first P) y) : PairedPath G side where
  pairs := P.pairs+1
  positive := by omega
  path :=
    { vertex := growVertex P x y
      injective := by
        intro i j equal
        have distinct : x≠y := fun h => by rw [h,Y] at X;cases X
        have ix := i.isLt
        have jx := j.isLt
        unfold growVertex at equal
        by_cases i0 : i.val=0
        · by_cases j0 : j.val=0
          · exact Fin.ext (by omega)
          · by_cases jEnd : j.val=2*P.pairs+1
            · exact False.elim (distinct (by simpa [i0,j0,jEnd] using equal))
            · simp only [dif_pos i0,dif_neg j0,dif_neg jEnd] at equal
              exact False.elim (freshX (List.mem_ofFn.2 ⟨_,equal.symm⟩))
        by_cases j0 : j.val=0
        · by_cases iEnd : i.val=2*P.pairs+1
          · exact False.elim (distinct (by simpa [i0,j0,iEnd] using equal.symm))
          · simp only [dif_neg i0,dif_neg iEnd,dif_pos j0] at equal
            exact False.elim (freshX (List.mem_ofFn.2 ⟨_,equal⟩))
        by_cases iEnd : i.val=2*P.pairs+1
        · by_cases jEnd : j.val=2*P.pairs+1
          · exact Fin.ext (by omega)
          · simp only [dif_neg i0,dif_pos iEnd,dif_neg j0,dif_neg jEnd] at equal
            exact False.elim (freshY (List.mem_ofFn.2 ⟨_,equal.symm⟩))
        by_cases jEnd : j.val=2*P.pairs+1
        · simp only [dif_neg i0,dif_neg iEnd,dif_neg j0,dif_pos jEnd] at equal
          exact False.elim (freshY (List.mem_ofFn.2 ⟨_,equal⟩))
        simp only [dif_neg i0,dif_neg iEnd,dif_neg j0,dif_neg jEnd] at equal
        have values := congrArg Fin.val (P.path.injective equal)
        change 2*P.pairs-i.val=2*P.pairs-j.val at values
        exact Fin.ext (by omega)
      step := by
        intro i
        have bound := i.isLt
        have positive := P.positive
        by_cases atStart : i.val=0
        · simpa [growVertex,atStart,last,show P.pairs≠0 by omega,show ¬1=2*P.pairs+1 by omega] using left
        by_cases ending : i.val+1=2*P.pairs+1
        · have zero : 2*P.pairs-i.val=0 := by omega
          simpa [growVertex,atStart,ending,first,zero,show i.val≠2*P.pairs+1 by omega] using right
        have e : 2*P.pairs-(i.val+1)+1=2*P.pairs-i.val := by omega
        have rev := (P.path.step ⟨2*P.pairs-(i.val+1),by omega⟩).symm
        simpa [growVertex,atStart,ending,e,show i.val≠2*P.pairs by omega,
          show i.val≠2*P.pairs+1 by omega] using rev }
  phase := by
    intro i
    have bound := i.isLt
    by_cases atStart : i.val=0
    · simpa [growVertex,atStart] using X
    by_cases ending : i.val=2*P.pairs+1
    · simpa [growVertex,atStart,ending] using Y
    have onOld := P.phase ⟨2*P.pairs-i.val,by have := P.positive;omega⟩
    have same : (2*P.pairs-i.val)%2=i.val%2 := by omega
    simpa [growVertex,atStart,ending,same] using onOld

private theorem growth_support {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) {x y : V} (X : side x=false) (Y : side y=true)
    (freshX : x∉P.support) (freshY : y∉P.support)
    (left : G.Adj x (last P)) (right : G.Adj (first P) y) :
    (growBoth P X Y freshX freshY left right).support.Perm (x::y::P.support) := by
  let Q := growBoth P X Y freshX freshY left right
  have different : x≠y := fun h => by rw [h,Y] at X;cases X
  have old : (x::y::P.support).Nodup :=
    List.nodup_cons.2 ⟨by simpa only [List.mem_cons,not_or] using ⟨different,freshX⟩,
      List.nodup_cons.2 ⟨freshY,P.support_nodup⟩⟩
  apply (List.perm_ext_iff_of_nodup Q.support_nodup old).2
  intro v
  rw [List.mem_cons,List.mem_cons]
  constructor
  · intro found
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 found
    change growVertex P x y i=x ∨ growVertex P x y i=y ∨ growVertex P x y i∈P.support
    unfold growVertex
    split
    · exact Or.inl rfl
    split
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr (List.mem_ofFn.2 ⟨_,rfl⟩))
  · rintro (rfl|rfl|old)
    · refine List.mem_ofFn.2 ⟨⟨0,by change 0<2*(P.pairs+1);omega⟩,?_⟩
      change growVertex P v y ⟨0,by omega⟩=v
      simp [growVertex]
    · refine List.mem_ofFn.2 ⟨⟨2*P.pairs+1,by change 2*P.pairs+1<2*(P.pairs+1);omega⟩,?_⟩
      change growVertex P x v ⟨2*P.pairs+1,_⟩=v
      simp [growVertex,show 2*P.pairs+1≠0 by omega]
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 old
    let j : Fin (2*(P.pairs+1)) := ⟨2*P.pairs-i.val,by omega⟩
    have start : j.val≠0 := by dsimp only [j];have := i.isLt;omega
    have finish : j.val≠2*P.pairs+1 := by dsimp only [j];omega
    have back : 2*P.pairs-j.val=i.val := by dsimp only [j];have := i.isLt;omega
    exact List.mem_ofFn.2 ⟨j,by simp [Q,growBoth,growVertex,start,finish,back]⟩

/-- Property (A) of GRS Lemma 3. Two exterior contacts would increase
the actual packed order by one pair while preserving disjointness. -/
theorem no_two_fresh_contacts {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (best : Best G side)
    (before after : List (PairedPath G side)) (P : PairedPath G side)
    (place : best.current.paths=before++P::after)
    {x y : V} (freshX : x∉supports best.current.paths) (freshY : y∉supports best.current.paths)
    (left : G.Adj x (last P)) (right : G.Adj (first P) y) : False := by
  have X : side x=false := by
    cases v : side x
    · rfl
    · exact False.elim (proper x (last P) left (v.trans (last_part P).symm))
  have Y : side y=true := by
    cases v : side y
    · exact False.elim (proper (first P) y right ((first_part P).trans v.symm))
    · rfl
  have distinct : x≠y := fun h => by rw [h,Y] at X;cases X
  have Pused : P.support⊆supports best.current.paths := by
    intro v hv
    exact List.mem_flatMap.2 ⟨P,by simp [place],hv⟩
  have fx : x∉P.support := fun h => freshX (Pused h)
  have fy : y∉P.support := fun h => freshY (Pused h)
  let Q := growBoth P X Y fx fy left right
  have move := growth_support P X Y fx fy left right
  have rotate : (supports before++[x,y]).Perm ([x,y]++supports before) := List.perm_append_comm
  have pass :
      (supports (before++Q::after)).Perm (x::y::supports best.current.paths) := by
    rw [place]
    simp only [supports,List.flatMap_append,List.flatMap_cons]
    have replacement := (move.append_right (supports after)).append_left (supports before)
    have translation := rotate.append_right (P.support++supports after)
    apply replacement.trans
    change (supports before++(x::y::(P.support++supports after))).Perm
      (x::y::(supports before++(P.support++supports after)))
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using translation
  have noRepeat : (x::y::supports best.current.paths).Nodup :=
    List.nodup_cons.2 ⟨by simpa only [List.mem_cons,not_or] using ⟨distinct,freshX⟩,
      List.nodup_cons.2 ⟨freshY,best.current.disjoint⟩⟩
  let replaced : Packing G side := ⟨before++Q::after,pass.nodup_iff.2 noRepeat⟩
  have lengths := pass.length_eq
  simp only [List.length_cons] at lengths
  change (supports replaced.paths).length=(supports best.current.paths).length+1+1 at lengths
  rw [replaced.support_length,best.current.support_length] at lengths
  have maximum := best.covering replaced
  omega

#check residue_independent
#print axioms residue_independent
#check no_two_fresh_contacts
#print axioms no_two_fresh_contacts

end Erdos556External.BipartitePackingResidue
