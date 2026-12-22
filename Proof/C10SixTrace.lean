module
import all C12SixTrace
import all Erdos556External.BicycleCyclePair
namespace Erdos556External.C10SixTrace
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open ActualOddBase BicycleCyclePair C12SixTrace
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

def valid (p m cap code : Nat) : Bool :=
  let kind := code%8
  let c := code/8
  if kind=3 then
    trace m cap c 9 0 && arc m (digit c 9) (digit c 0)
  else if kind=6 then
    trace m cap c 5 0 && (digit c 0==p+1) && (digit c 5==p+7) &&
      decide (∀ j : Fin 6,p<digit c j.val)
  else
    let d := p+(kind+1)
    trace m cap c d 0 && decide (d≤9) && (digit c 0==0) && (digit c d==p)

def Missing {V : Type u} {p : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1))
    (Q : Path G.Adj 7) : Prop :=
  ¬∃ r,3≤r ∧ r≤5 ∧ ∃ R : Path G.Adj (r+1),
    R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last 6) ∧
    ∀ i j,P.vertex i≠R.vertex j

private theorem read {V : Type u} {G : SimpleGraph V} {v : Nat→V} {cap m n c : Nat}
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j)
    (sound : Sound G v cap m) (check : trace m cap c n 0=true) :
    ∃ R : Path G.Adj (n+1),∀ i,R.vertex i=v (digit c i.val) := by
  obtain ⟨low,diff,edges⟩ := trace_sound check
  have small (i : Fin (n+1)) : digit c i.val<cap := (low i.val (by have:=i.isLt;omega)).1
  have unique : Function.Injective (fun i : Fin (n+1)=>v (digit c i.val)) := by
    intro i j eq
    have same := inj _ _ (small i) (small j) eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (diff _ _ h (by have:=j.isLt;omega) same).elim
    · exact h
    exact (diff _ _ h (by have:=i.isLt;omega) same.symm).elim
  exact ⟨⟨_,unique,fun i=>sound _ _ (small i.castSucc) (small i.succ) (edges i.val i.isLt)⟩,fun _=>rfl⟩

theorem impossible {V : Type u} [Fintype V] {G : SimpleGraph V} {p : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7)
    (none : ¬(labelled G).HasCycleLength 10) (absent : ¬ExtendsBy P (9-p))
    (missing : Missing P Q)
    {v : Nat→V} {cap m code : Nat} (inside : p+8≤cap)
    (onP : ∀ i : Fin (p+1),v i.val=P.vertex i) (onQ : ∀ i : Fin 7,v (p+1+i.val)=Q.vertex i)
    (inj : ∀ i j,i<cap→j<cap→v i=v j→i=j)
    (sound : Sound G v cap m) (cert : valid p m cap code=true) : False := by
  let c := code/8
  unfold valid at cert
  dsimp only at cert
  split at cert
  · obtain ⟨check,last⟩ := Bool.and_eq_true_iff.mp cert
    obtain ⟨R,tags⟩ := read inj sound check
    have bounds := (trace_sound check).1
    have edge : G.Adj (R.vertex (Fin.last 9)) (R.vertex 0) := by
      rw [tags,tags]
      exact sound _ _ (bounds 9 (by decide)).1 (bounds 0 (by decide)).1 last
    let T := labelledPath G R
    have ends : (labelled G).Adj (T.vertex (Fin.last 9)) (T.vertex 0) := by
      change G.Adj ((Fintype.equivFin V).symm ((Fintype.equivFin V) (R.vertex (Fin.last 9))))
        ((Fintype.equivFin V).symm ((Fintype.equivFin V) (R.vertex 0)))
      simpa only [Equiv.symm_apply_apply] using edge
    apply none
    have finish : (labelled G).Adj (T.vertex ⟨9,by decide⟩) (T.vertex 0) := ends
    have rim := (labelled G).cycle_embedding_of_closed_path T
      (show (labelled G).Adj ((Fintype.equivFin V) (R.vertex ⟨9,by decide⟩))
        ((Fintype.equivFin V) (R.vertex 0)) from finish)
    exact ⟨T.vertex,T.injective,rim⟩
  split at cert
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
    obtain ⟨⟨⟨check,first⟩,last⟩,out⟩ := cert
    obtain ⟨R,tags⟩ := read inj sound check
    apply missing
    refine ⟨5,by decide,by decide,R,?_,?_,?_⟩
    · rw [tags]
      change v (digit c 0)=Q.vertex 0
      rw [show digit c 0=p+1 from first]
      exact onQ 0
    · rw [tags]
      change v (digit c 5)=Q.vertex (Fin.last 6)
      rw [show digit c 5=p+7 from last]
      exact onQ (Fin.last 6)
    intro i j same
    rw [tags,←onP i] at same
    have low := (trace_sound check).1 j.val (by have:=j.isLt;omega)
    have eq := inj _ _ (by have:=i.isLt;omega) low.1 same
    have := out j
    have := i.isLt
    omega
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨check,hi⟩,first⟩,last⟩ := cert
  obtain ⟨R,tags⟩ := read inj sound check
  apply absent
  refine ⟨code%8+1,by omega,by omega,R,?_,?_⟩
  · rw [tags]
    change v (digit c 0)=P.vertex 0
    rw [show digit c 0=0 from first]
    exact onP 0
  rw [tags]
  change v (digit c (p+(code%8+1)))=P.vertex (Fin.last p)
  rw [show digit c (p+(code%8+1))=p from last]
  exact onP (Fin.last p)

#print axioms impossible
end Erdos556External.C10SixTrace
