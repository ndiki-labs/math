module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import all C64CrossFans

namespace Erdos556External.C64ShortRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false

macro "c64RecruitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem recruit {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (h : Nat) (room : h+3≤q)
    (budget : let W:=firstRows (liftOutside P Q apart) h room
      let row (r : Fin 4) (z : Exterior P Q apart) := G.Adj (W r).val z.val.val
      Fintype.card (Exterior P Q apart)+2 <
        Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 2) := by
  classical
  let Z := Exterior P Q apart
  let W := firstRows (liftOutside P Q apart) h room
  let row (r : Fin 4) (z : Z) := G.Adj (W r).val z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  have rowCard (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    (c64RecruitFact% Erdos556External.TwoPathExtension.filter_card) (row r)
  change Fintype.card Z+2<Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
    Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} at budget
  rw [rowCard 0,rowCard 1,rowCard 2,rowCard 3] at budget
  have edgeAt {i : Fin 4} {z : Z} (hit : z∈S i) : row i z := (Finset.mem_filter.mp hit).2
  have quiet (i j : Fin 4) (step : i.val+1=j.val) : (S i∩S j).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨left,right⟩ := Finset.mem_inter.mp member
    exact consecutive_disjoint G P Q apart detour h room i j step z ⟨edgeAt left,edgeAt right⟩
  have z01 := quiet 0 1 (by decide)
  have z12 := quiet 1 2 (by decide)
  have z23 := quiet 2 3 (by decide)
  have crossing : ¬(0<(S 0∩S 2).card ∧ 0<(S 1∩S 3).card) := by
    rintro ⟨first,last⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp first
    obtain ⟨y,hy⟩ := Finset.card_pos.mp last
    obtain ⟨hx0,hx2⟩ := Finset.mem_inter.mp hx
    obtain ⟨hy1,hy3⟩ := Finset.mem_inter.mp hy
    have different : x.val≠y.val := by
      intro same
      have equal : x=y := Subtype.ext same
      exact consecutive_disjoint G P Q apart detour h room 0 1 (by decide) x
        ⟨edgeAt hx0,equal.symm ▸ edgeAt hy1⟩
    exact detour (C64CrossFans.extend (fun _ _ e=>e.symm) P Q apart h room x y different
      (show G.Adj (Q.vertex ⟨h,by omega⟩) x.val.val from (show row 0 x from edgeAt hx0)).symm (show G.Adj (Q.vertex ⟨h+2,by omega⟩) x.val.val from edgeAt hx2).symm
      (show G.Adj (Q.vertex ⟨h+1,by omega⟩) y.val.val from edgeAt hy1).symm (show G.Adj (Q.vertex ⟨h+3,by omega⟩) y.val.val from edgeAt hy3).symm)
  change Nonempty (FourRowNonconsecutive.Witnesses row 2)
  by_contra missing
  have one (i j : Fin 4) (separated : i.val+1<j.val) : (S i∩S j).card≤1 := by
    by_contra! hits
    let A := {z : Z // z∈S i∩S j}
    have size : Fintype.card A=(S i∩S j).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨choose⟩ : Nonempty (Fin 2 ↪ A) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,size];omega)
    apply missing
    refine ⟨⟨i,j,separated,fun k=>(choose k).val,fun _ _ e=>choose.injective (Subtype.ext e),?_,?_⟩⟩
    · intro k
      exact edgeAt (Finset.mem_inter.mp (choose k).property).1
    intro k
    exact edgeAt (Finset.mem_inter.mp (choose k).property).2
  have z02 := one 0 2 (by decide)
  have z03 := one 0 3 (by decide)
  have z13 := one 1 3 (by decide)
  have count := (c64RecruitFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have size : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  omega

#print axioms recruit
end Erdos556External.C64ShortRecruit
