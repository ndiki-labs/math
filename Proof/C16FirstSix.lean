module
import all C16Shift
namespace Erdos556External.C16FirstSix
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C16Shift C18ShiftCharge C18ShiftData.initial6
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

def allowedSix (x : Coordinates 6 6) : Bool :=
  decide (x.1.val≠x.2.val ∧ ¬(x.1.val=4 ∧ x.2.val=1) ∧ ¬(x.1.val=4 ∧ x.2.val=2) ∧
    ¬(x.1.val=5 ∧ x.2.val=2))

theorem cost : feasible fee allowedSix := by decide +kernel

theorem bound : Fintype.card {x : Coordinates 6 6 // allowedSix x=true}=33 := by decide +kernel

theorem total {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (detour : ¬OutsideExtension P Q) (missing : ¬Target (G:=G) P Q apart)
    (z : Exterior P Q apart)
    (a : ¬G.Adj (Q.vertex 1) (Q.vertex 4)) (b : ¬G.Adj (Q.vertex 2) (Q.vertex 4))
    (c : ¬G.Adj (Q.vertex 2) (Q.vertex 5)) :
    6*δ ≤ (∑ i : Fin 6,contacts P (C16Rows.vertex z (C16Rows.initial i)))+
      Fintype.card (Exterior P Q apart) + 33 := by
  classical
  have admissible (i : Fin 6) (j : Fin 7) (edge : G.Adj (Q.vertex (rows i)) (Q.vertex j)) :
      allowedSix (i,j)=true := by
    apply decide_eq_true
    refine ⟨?_,?_,?_,?_⟩
    · intro same
      rw [show rows i=j from Fin.ext same] at edge
      exact G.irrefl edge
    · rintro ⟨left,right⟩
      rw [show rows i=4 from Fin.ext left,show j=1 from Fin.ext right] at edge
      exact a edge.symm
    · rintro ⟨left,right⟩
      rw [show rows i=4 from Fin.ext left,show j=2 from Fin.ext right] at edge
      exact b edge.symm
    rintro ⟨left,right⟩
    rw [show rows i=5 from Fin.ext left,show j=2 from Fin.ext right] at edge
    exact c edge.symm
  let Z := Exterior P Q apart
  let u (i : Fin 6) := contacts P (Q.vertex (rows i))
  let v (i : Fin 6) := contacts Q (Q.vertex (rows i))
  let deg (i : Fin 6) := Fintype.card {y : Z // G.Adj (Q.vertex (rows i)) y.val.val}
  have pay := charge G P Q apart detour (by decide) rows fee code allowedSix good cost admissible
    (fun i j lt=>C16Shift.unique detour missing (rows i) (rows j) lt (decide_eq_true (Or.inr j.isLt)))
  rw [bound] at pay
  change (∑ i : Fin 6,v i)+(∑ i : Fin 6,deg i)≤Fintype.card Z+33 at pay
  have one (i : Fin 6) : δ≤u i+v i+deg i := by
    let x : Outside P := ⟨Q.vertex (rows i),fun j=>apart j (rows i)⟩
    have low := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at low
    exact low
  have all := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 6))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at all
  simp only [C16Rows.initial,C16Rows.base]
  change 6*δ≤(∑ i : Fin 6,u i)+Fintype.card Z+33
  omega
#print axioms total
end Erdos556External.C16FirstSix
