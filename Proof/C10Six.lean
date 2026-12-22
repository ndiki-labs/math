module
import all C10SixPlan60
import all C10SixPlan61
import all C10SixPlan70
import all C10SixPlan71
import all C10SixPhysical

namespace Erdos556External.C10Six
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open ActualOddBase C10SixTrace C10SixPlan C10SixPhysical
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

private def backward {V : Type u} {q : Nat} {G : SimpleGraph V} (Q : Path G.Adj (q+1)) :
    Path G.Adj (q+1) :=
  ⟨fun i=>Q.vertex i.rev, Q.injective.comp Fin.rev_injective,by
    intro k
    change G.Adj (Q.vertex (Fin.castSucc (n:=q) k).rev) (Q.vertex (Fin.succ (n:=q) k).rev)
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (Q.step (Fin.rev (n:=q) k)).symm⟩


private theorem reverse {V : Type u} {p : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1))
    (absent : ¬ExtendsBy P (9-p)) : ¬ExtendsBy (backward P) (9-p) := by
  rintro ⟨d,positive,small,R,first,last⟩
  apply absent
  change R.vertex 0=P.vertex (Fin.rev 0) at first
  change R.vertex (Fin.last (p+d))=P.vertex (Fin.last p).rev at last
  rw [Fin.rev_zero] at first
  rw [Fin.rev_last] at last
  refine ⟨d,positive,small,backward R,?_,?_⟩
  · change R.vertex (Fin.rev 0)=P.vertex 0
    rwa [Fin.rev_zero]
  change R.vertex (Fin.last (p+d)).rev=P.vertex (Fin.last p)
  rwa [Fin.rev_last]

private theorem flip {V : Type u} {p : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) (missing : Missing P Q) : Missing (backward P) (backward Q) := by
  rintro ⟨r,lo,hi,R,first,last,apart⟩
  apply missing
  change R.vertex 0=Q.vertex (Fin.rev 0) at first
  change R.vertex (Fin.last r)=Q.vertex (Fin.last 6).rev at last
  rw [Fin.rev_zero] at first
  rw [Fin.rev_last] at last
  refine ⟨r,lo,hi,backward R,?_,?_,?_⟩
  · change R.vertex (Fin.rev 0)=Q.vertex 0
    rwa [Fin.rev_zero]
  · change R.vertex (Fin.last r).rev=Q.vertex (Fin.last 6)
    rwa [Fin.rev_last]
  intro i j
  have ne := apart i.rev j.rev
  change P.vertex i.rev.rev≠R.vertex j.rev at ne
  rw [Fin.rev_rev] at ne
  exact ne

private theorem endpoint {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (closed : G.Adj (P.vertex 0) (P.vertex (Fin.last p))) (cycleFree : ¬(labelled G).HasCycleLength 10)
    (absent : ¬ExtendsBy P (9-p)) (i j : Fin (p+1)) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 6)) (P.vertex j))
    (long : 6≤p) (roof : p≤7) (stock : 6≤δ) (ord : Fintype.card V≤3*δ+9)
    (margin : Fintype.card V+1≤4*δ) (missing : Missing P Q) (left : i.val≤1) : False := by
  have cases : p=6 ∨ p=7 := by omega
  have turns : i.val=0 ∨ i.val=1 := by omega
  rcases cases with rfl|rfl <;> rcases turns with h|h
  · exact close G minimum P Q apart closed cycleFree absent i j gap enter leave roof stock ord
      margin missing 113521002311934763821166226175360817315861449054622799909662225143617028290 (by rw [h];decide +kernel) (fun _ b=>refute60 b)
  · exact close G minimum P Q apart closed cycleFree absent i j gap enter leave roof stock ord
      margin missing 113962714078129359903562050550546547029888921900242436714643822391950835778 (by rw [h];decide +kernel) (fun _ b=>refute61 b)
  · exact close G minimum P Q apart closed cycleFree absent i j gap enter leave roof stock ord
      margin missing 59401907170882337258848027404018884258744267148141802246613547780700871779942786 (by rw [h];decide +kernel) (fun _ b=>refute70 b)
  · exact close G minimum P Q apart closed cycleFree absent i j gap enter leave roof stock ord
      margin missing 59517699260119653454271598389027572188898282331358348284421122852444826552762498 (by rw [h];decide +kernel) (fun _ b=>refute71 b)

theorem impossible {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (closed : G.Adj (P.vertex 0) (P.vertex (Fin.last p))) (cycleFree : ¬(labelled G).HasCycleLength 10)
    (absent : ¬ExtendsBy P (9-p)) (i j : Fin (p+1)) (gap : i.val+4=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last 6)) (P.vertex j))
    (long : 6≤p) (roof : p≤7) (stock : 6≤δ) (ord : Fintype.card V≤3*δ+9)
    (margin : Fintype.card V+1≤4*δ)
    (missing : ¬∃ r,3≤r ∧ r≤5 ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 6) ∧ ∀ i j,P.vertex i≠R.vertex j) :
    False := by
  by_cases left : i.val≤1
  · exact endpoint G minimum P Q apart closed cycleFree absent i j gap enter leave
      long roof stock ord margin missing left
  have positions : j.rev.val+4=i.rev.val ∧ j.rev.val≤1 := by
    simp only [Fin.val_rev]
    have := j.isLt
    omega
  have shut : G.Adj ((backward P).vertex 0) ((backward P).vertex (Fin.last p)) := by
    change G.Adj (P.vertex (Fin.rev 0)) (P.vertex (Fin.last p).rev)
    rw [Fin.rev_zero,Fin.rev_last]
    exact closed.symm
  exact endpoint G minimum (backward P) (backward Q) (fun a b=>apart a.rev b.rev) shut cycleFree
    (reverse P absent) j.rev i.rev positions.1
    (by change G.Adj (P.vertex j.rev.rev) (Q.vertex (Fin.rev 0));rw [Fin.rev_rev,Fin.rev_zero];exact leave.symm)
    (by change G.Adj (Q.vertex (Fin.last 6).rev) (P.vertex i.rev.rev);rw [Fin.rev_last,Fin.rev_rev];exact enter.symm)
    long roof stock ord margin (flip P Q missing) positions.2

#print axioms impossible
end Erdos556External.C10Six
