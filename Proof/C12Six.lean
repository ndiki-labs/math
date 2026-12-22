module
import all C12SixPlan0
import all C12SixPlan1
import all C12SixPlan2
import all C12SixPhysical

namespace Erdos556External.C12Six
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open C12SixPlan C12SixPhysical
set_option autoImplicit false
set_option maxHeartbeats 2300000
universe u

private def backward {V : Type u} {q : Nat} {G : SimpleGraph V} (Q : Path G.Adj (q+1)) :
    Path G.Adj (q+1) :=
  ⟨fun i=>Q.vertex i.rev, Q.injective.comp Fin.rev_injective,by
    intro k
    change G.Adj (Q.vertex (Fin.castSucc (n:=q) k).rev) (Q.vertex (Fin.succ (n:=q) k).rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (Q.step (Fin.rev (n:=q) k)).symm⟩

private theorem reverse {V : Type u} {G : SimpleGraph V} (P : Path G.Adj 10)
    (absent : ¬ExtendsBy P 2) : ¬ExtendsBy (backward P) 2 := by
  rintro ⟨d,positive,small,R,first,last⟩
  apply absent
  change R.vertex 0=P.vertex (Fin.rev 0) at first
  change R.vertex (Fin.last (9+d))=P.vertex (Fin.last 9).rev at last
  rw [Fin.rev_zero] at first
  rw [Fin.rev_last] at last
  refine ⟨d,positive,small,backward R,?_,?_⟩
  · change R.vertex (Fin.rev 0)=P.vertex 0
    rwa [Fin.rev_zero]
  change R.vertex (Fin.last (9+d)).rev=P.vertex (Fin.last 9)
  rwa [Fin.rev_last]

private theorem endpoint {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 10) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P 2) (i j : Fin 10) (gap : i.val+5=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 6)) (P.vertex j))
    (stock : 8≤δ) (ord : Fintype.card V≤3*δ+9) (margin : Fintype.card V+1≤4*δ) (left : i.val≤2) : False := by
  have cases : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases cases with h|h|h
  · exact close G minimum P Q apart absent i j gap enter leave stock ord margin
      16312357568048808234861879885459166487413088479991019562713694935404120477158533255107183618 (by rw [h];decide +kernel) (fun _ b=>refute0 b)
  · exact close G minimum P Q apart absent i j gap enter leave stock ord margin
      16328271911613921407410852117399864755828798617682423569297703612735250124460890621056647170 (by rw [h];decide +kernel) (fun _ b=>refute1 b)
  · exact close G minimum P Q apart absent i j gap enter leave stock ord margin
      16360100598744147752508796581281261292660218893070806704962572084783760662614490495824691202 (by rw [h];decide +kernel) (fun _ b=>refute2 b)

theorem impossible {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 10) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P 2) (i j : Fin 10) (gap : i.val+5=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 6)) (P.vertex j))
    (stock : 8≤δ) (ord : Fintype.card V≤3*δ+9) (margin : Fintype.card V+1≤4*δ) : False := by
  by_cases left : i.val≤2
  · exact endpoint G minimum P Q apart absent i j gap enter leave stock ord margin left
  have positions : j.rev.val+5=i.rev.val ∧ j.rev.val≤2 := by
    have checked : ∀ i j : Fin 10,i.val+5=j.val→¬i.val≤2→j.rev.val+5=i.rev.val ∧ j.rev.val≤2 := by decide
    exact checked i j gap left
  exact endpoint G minimum (backward P) (backward Q) (fun a b=>apart a.rev b.rev)
    (reverse P absent) j.rev i.rev positions.1
    (by change G.Adj (P.vertex j.rev.rev) (Q.vertex (Fin.rev 0));rw [Fin.rev_rev,Fin.rev_zero];exact leave.symm)
    (by change G.Adj (Q.vertex (Fin.last 6).rev) (P.vertex i.rev.rev);rw [Fin.rev_last,Fin.rev_rev];exact enter.symm)
    stock ord margin positions.2

theorem shorten {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 10) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ExtendsBy P 2) (i j : Fin 10) (gap : i.val+5=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 6)) (P.vertex j))
    (stock : 8≤δ) (ord : Fintype.card V≤3*δ+9) (margin : Fintype.card V+1≤4*δ) :
    ∃ r,4≤r ∧ r≤5 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 6) ∧
      ∀ i j,P.vertex i≠R.vertex j :=
  (impossible G minimum P Q apart absent i j gap enter leave stock ord margin).elim

#print axioms impossible
#print axioms shorten
end Erdos556External.C12Six
