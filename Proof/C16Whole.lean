module
import all C16Shift
import all C16Charge

namespace Erdos556External.C16Whole
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C16Shift C16Charge
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u

def allowed {q : Nat} (joined : Bool) (a : Index q × Index q) : Bool :=
  decide (a.1≠a.2 ∧ (joined=true ∨ (a.1≠0 ∨ a.2≠Fin.last q) ∧ (a.2≠0 ∨ a.1≠Fin.last q)))

private theorem cardinal {Z : Type u} [Fintype Z] (active : Z→Prop) (yes : ∀ z,active z) :
    Fintype.card {z : Z // active z}=Fintype.card Z :=
  Fintype.card_congr ⟨fun z=>z.val,fun z=>⟨z,yes z⟩,fun _=>rfl,fun _=>rfl⟩

theorem total {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (lo : 5≤q) (hi : q≤6) (minimum : ∀ x,δ≤degree G.Adj x)
    (detour : ¬OutsideExtension P Q) (missing : ¬Target (G:=G) P Q apart)
    (none : ¬∃ z : Exterior P Q apart,Pure z)
    (joined : Bool) (edge : G.Adj (Q.vertex 0) (Q.vertex (Fin.last q))→joined=true) :
    (q+1)*δ ≤ (∑ i : Fin (q+1),contacts P (Q.vertex i))+
      Fintype.card (Exterior P Q apart) + (if joined then (q+1)*q else (q+1)*q-2) := by
  classical
  have cost : Payable (k:=q+1) (q:=q) eligible cycleFee (allowed joined) := by
    rcases (show q=5 ∨ q=6 by omega) with rfl|rfl <;> cases joined <;> decide +kernel
  have count : Fintype.card {a : Index q × Index q // allowed joined a=true}=
      (if joined then (q+1)*q else (q+1)*q-2) := by
    rcases (show q=5 ∨ q=6 by omega) with rfl|rfl <;> cases joined <;> decide +kernel
  have admissible (i j : Index q) (adj : G.Adj (Q.vertex i) (Q.vertex j)) :
      allowed joined (i,j)=true := by
    apply decide_eq_true
    change i≠j ∧ (joined=true ∨ (i≠0 ∨ j≠Fin.last q) ∧ (j≠0 ∨ i≠Fin.last q))
    refine ⟨?_,?_⟩
    · intro eq
      rw [eq] at adj
      exact G.irrefl adj
    by_cases yes : joined=true
    · exact Or.inl yes
    right
    constructor
    · by_cases start : i=0
      · right
        intro finish
        rw [start,finish] at adj
        exact yes (edge adj)
      exact Or.inl start
    by_cases start : j=0
    · right
      intro finish
      rw [start,finish] at adj
      exact yes (edge adj.symm)
    exact Or.inl start
  let Z := Exterior P Q apart
  let line (i : Fin (q+1)) (z : Z) := G.Adj (Q.vertex i) z.val.val
  have ready (z : Z) : ∃ a : Index q,∀ i,line i z →
      line a z ∧ (a < i → eligible (a,i)=true) ∧ (i<a → eligible (i,a)=true) := by
    by_cases midway : ∃ i : Index q,0 < i.val ∧ i.val<q ∧ line i z
    · obtain ⟨a,positive,short,hit⟩ := midway
      exact ⟨a,fun i _=>⟨hit,fun _=>decide_eq_true (Or.inl positive),fun _=>decide_eq_true (Or.inr short)⟩⟩
    have clean (i : Index q) (pos : 0 < i.val) (lt : i.val<q) : ¬line i z :=
      fun e=>midway ⟨i,pos,lt,e⟩
    have ok (i j : Index q) (left : line i z) (right : line j z) : eligible (i,j)=true := by
      apply decide_eq_true
      change 0 < i.val ∨ j.val<q
      by_contra! both
      have start : i=0 := Fin.ext (show i.val=0 by omega)
      have finish : j=Fin.last q := Fin.ext (show j.val=q by have:=j.isLt;omega)
      rw [start] at left
      rw [finish] at right
      exact none ⟨z,left,right,clean⟩
    by_cases some : ∃ i,line i z
    · obtain ⟨a,hit⟩ := some
      exact ⟨a,fun i h=>⟨hit,fun _=>ok _ _ hit h,fun _=>ok _ _ h hit⟩⟩
    exact ⟨0,fun i h=>(some ⟨i,h⟩).elim⟩
  have pay := bill G P Q apart minimum Q.vertex (fun i j=>apart j i) (fun _=>True)
    eligible cycleFee (allowed joined) cost admissible (fun _ _ _=>True.intro) ready
    (fun i j lt _ z left right=>C16Shift.charged (G:=G) lo hi detour i j lt z left right)
    (C16Shift.unique detour missing)
  have card := cardinal (Z:=Z) (fun _=>True) (fun _=>True.intro)
  rw [card,count] at pay
  exact pay

#print axioms total
end Erdos556External.C16Whole
