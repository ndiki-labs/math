module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import all Odd36CrossCharge

namespace Erdos556External.FourRowSparseFans
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open scoped Classical
set_option autoImplicit false
universe u

macro "fourRowSparseLedger%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension
    `Erdos556External.TwoPathExtension.four_sets_bound))

theorem score_le {V : Type u} [Fintype V] {p q a : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬OutsideExtension P Q)
    (h : Nat) (room : h+3≤q)
    (none : ¬Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) a)) :
    fourSum (fun r=>Fintype.card {z : Exterior P Q apart //
      G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val})≤
      Fintype.card (Exterior P Q apart)+2*(a-1) := by
  classical
  let Z := Exterior P Q apart
  let A := firstRows (liftOutside P Q apart) h room
  let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  have card (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    Fintype.card_of_subtype _ (by simp [S])
  have edge {r : Fin 4} {z : Z} (mem : z∈S r) : row r z :=
    (Finset.mem_filter.mp mem).2
  have adjacent (r s : Fin 4) (step : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z join
    obtain ⟨a,b⟩ := Finset.mem_inter.mp join
    exact consecutive_disjoint G P Q apart absent h room r s step z ⟨edge a,edge b⟩
  have sparse (r s : Fin 4) (gap : r.val+1<s.val) : (S r∩S s).card≤a-1 := by
    by_contra! many
    let C := {z : Z // z∈S r∩S s}
    have size : Fintype.card C=(S r∩S s).card :=
      Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨pick⟩ : Nonempty (Fin a ↪ C) := Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_fin,size];omega)
    exact none ⟨⟨r,s,gap,fun j=>(pick j).val,fun _ _ eq=>pick.injective (Subtype.ext eq),
      fun j=>edge (Finset.mem_inter.mp (pick j).property).1,
      fun j=>edge (Finset.mem_inter.mp (pick j).property).2⟩⟩
  have diagonals : (S 0∩S 2).card+(S 1∩S 3).card≤a-1 := by
    have leftBound := sparse 0 2 (by decide)
    have rightBound := sparse 1 3 (by decide)
    by_contra! many
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<(S 0∩S 2).card)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0<(S 1∩S 3).card)
    obtain ⟨x0,x2⟩ := Finset.mem_inter.mp hx
    obtain ⟨y1,y3⟩ := Finset.mem_inter.mp hy
    exact Odd36CrossCharge.no_crossed_pair G P Q apart absent h room x y
      (edge x0).symm (edge x2).symm (edge y1).symm (edge y3).symm
  have e01 := adjacent 0 1 (by decide)
  have e12 := adjacent 1 2 (by decide)
  have e23 := adjacent 2 3 (by decide)
  have outer := sparse 0 3 (by decide)
  have unionSize := Finset.card_le_univ (((S 0∪S 1)∪S 2)∪S 3)
  have ledger := (fourRowSparseLedger%) (S 0) (S 1) (S 2) (S 3)
  change fourSum (fun r=>Fintype.card {z // row r z})≤Fintype.card Z+2*(a-1)
  unfold fourSum
  dsimp only
  rw [card 0,card 1,card 2,card 3]
  omega

theorem recruit {V : Type u} [Fintype V] {p q a : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬OutsideExtension P Q)
    (h : Nat) (room : h+3≤q)
    (rich : Fintype.card (Exterior P Q apart)+2*(a-1)<
      fourSum (fun r=>Fintype.card {z : Exterior P Q apart //
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val})) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) a) := by
  by_contra none
  exact (not_le_of_gt rich) (score_le G P Q apart absent h room none)

#print axioms recruit

#print axioms score_le
end Erdos556External.FourRowSparseFans
