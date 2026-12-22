module
import all C13BrandtDirectedTour
import all C12ShortCircumference
import Mathlib.Data.Fintype.Prod

/-! Christian Hissibini, private. A balanced bipartite cut with at most
b-2 missing edges has a spanning path with any prescribed opposite
endpoints. The proof checks the density hypothesis used by Brandt
after his deletion and balancing steps. -/
namespace Erdos556External.C13BrandtPrescribedBipartite

open RamseyC12
open C12SpokeNormalization (idx idx_bijection)
open C12ShortCircumference (relation)
open C13BrandtDirectedTour (Tour spanning)

set_option autoImplicit false
set_option maxRecDepth 16384

def absent {n b : Nat} (G : Graph n) (A B : Fin b ↪ Fin n) : Finset (Fin b×Fin b) :=
  Finset.univ.filter (fun ab=>G.adj (A ab.1) (B ab.2)=false)

private theorem idx_comm {m : Nat} (i j : Fin m) : idx i j=idx j i := by
  apply Fin.ext
  change (i.val+j.val)%m=(j.val+i.val)%m
  rw [Nat.add_comm]

private theorem matching {n m : Nat} (G : Graph n) (A B : Fin (m+1) ↪ Fin n)
    (budget : (absent G A B).card<m) :
    ∃ shift : Fin m,∀ i : Fin m,G.adj (A i.succ) (B (idx shift i).succ)=true := by
  classical
  by_contra! broken
  let f (s : Fin m) : Fin m := Classical.choose (broken s)
  have bad (s : Fin m) : G.adj (A (f s).succ) (B (idx s (f s)).succ)=false :=
    Bool.eq_false_of_ne_true (Classical.choose_spec (broken s))
  let pair (s : Fin m) := ((f s).succ,(idx s (f s)).succ)
  have inject : Function.Injective pair := by
    intro s t same
    have first : f s=f t := Fin.succ_inj.mp (congrArg Prod.fst same)
    have second : idx s (f s)=idx t (f t) := Fin.succ_inj.mp (congrArg Prod.snd same)
    rw [←first,idx_comm s (f s),idx_comm t (f s)] at second
    exact (idx_bijection (f s)).1 second
  have fit : (Finset.univ.map (⟨pair,inject⟩ : Fin m ↪ (Fin (m+1)×Fin (m+1)))).card≤
      (absent G A B).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp hx
    change pair s∈absent G A B
    unfold absent
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad s⟩
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at fit
  omega

private theorem shift_next {m : Nat} (i j : Fin m) :
    idx i (Erdos556.next j)=Erdos556.next (idx i j) := by
  apply Fin.ext
  change (i.val+(j.val+1)%m)%m=((i.val+j.val)%m+1)%m
  rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]

private theorem idx_zero {m : Nat} (i z : Fin m) (zero : z.val=0) : idx i z=i := by
  apply Fin.ext
  change (i.val+z.val)%m=i.val
  rw [zero,Nat.add_zero,Nat.mod_eq_of_lt i.isLt]

private theorem next_injective (m : Nat) : Function.Injective (Erdos556.next : Fin m→Fin m) := by
  intro i j h
  have eq := congrArg Fin.val h
  change (i.val+1)%m=(j.val+1)%m at eq
  have ilo := i.isLt
  have jlo := j.isLt
  apply Fin.ext
  by_cases ilt : i.val+1<m <;> by_cases jlt : j.val+1<m
  · rw [Nat.mod_eq_of_lt ilt,Nat.mod_eq_of_lt jlt] at eq
    omega
  · rw [Nat.mod_eq_of_lt ilt,show j.val+1=m by omega,Nat.mod_self] at eq
    omega
  · rw [show i.val+1=m by omega,Nat.mod_self,Nat.mod_eq_of_lt jlt] at eq
    omega
  omega

theorem from_zero {n m : Nat} (G : Graph n) (A B : Fin (m+1) ↪ Fin n)
    (apart : Disjoint (Set.range A) (Set.range B)) (budget : (absent G A B).card+1≤m) :
    Nonempty ((relation G).SimplePath (2*m+1) (A 0) (B 0)) := by
  classical
  obtain ⟨shift,ledger⟩ := matching G A B (by omega)
  let reorder : Fin (m+1)→Fin (m+1) := Fin.cases 0 (fun i=>(idx shift i).succ)
  have reorder_zero : reorder 0=0 := rfl
  have ordered : Function.Injective reorder := by
    intro i j h
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · rename_i v
      have bad : 0=(idx shift v).succ := h
      exact (Fin.succ_ne_zero _ bad.symm).elim
    · rename_i u
      have bad : (idx shift u).succ=0 := h
      exact (Fin.succ_ne_zero _ bad).elim
    rename_i u v
    have same : (idx shift u).succ=(idx shift v).succ := h
    exact congrArg Fin.succ ((idx_bijection shift).1 (Fin.succ_inj.mp same))
  have inner (i : Fin (m+1)) (nz : i≠0) : G.adj (A i) (B (reorder i))=true := by
    induction i using Fin.cases with
    | zero => exact (nz rfl).elim
    | succ j => exact ledger j
  let arc (a b : Fin (m+1)) := G.adj (A a) (B (reorder b))
  have enough : (C13BrandtDirectedTour.missing arc (Finset.univ : Finset (Fin (m+1)))).card+2≤
      (Finset.univ : Finset (Fin (m+1))).card := by
    let view : (Fin (m+1)×Fin (m+1)) ↪ (Fin (m+1)×Fin (m+1)) :=
      ⟨fun p=>(p.1,reorder p.2),by
        intro x y h
        have left := congrArg (fun p : Fin (m+1)×Fin (m+1)=>p.1) h
        have right := congrArg (fun p : Fin (m+1)×Fin (m+1)=>p.2) h
        exact Prod.ext left (ordered right)⟩
    have bound := Finset.card_le_card (show (C13BrandtDirectedTour.missing arc Finset.univ).map view⊆absent G A B from by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
      unfold absent
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.2⟩)
    rw [Finset.card_map] at bound
    rw [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨⟨size,eq,label,whole,links⟩⟩ := spanning arc Finset.univ enough
  have eqSize : size=m+1 := by simpa only [Finset.card_univ,Fintype.card_fin] using eq
  clear eq
  subst size
  have zeroIn : (0 : Fin (m+1))∈Set.range label := by rw [whole];simp
  obtain ⟨start,zeroAt⟩ := zeroIn
  let token (i : Fin (m+1)) := label (idx start i)
  have inject : Function.Injective token := label.injective.comp (idx_bijection start).1
  have token0 : token 0=0 := by
    change label (idx start 0)=0
    rw [idx_zero start 0 rfl,zeroAt]
  have arcs (i : Fin (m+1)) : arc (token i) (token (Erdos556.next i))=true := by
    change arc (label (idx start i)) (label (idx start (Erdos556.next i)))=true
    rw [shift_next]
    exact links _
  let block (i : Fin (2*m+1+1)) : Fin (m+1) := ⟨i.val/2,by have := i.isLt;omega⟩
  let vertex (i : Fin (2*m+1+1)) : Fin n :=
    if i.val%2=0 then A (token (block i)) else B (reorder (token (Erdos556.next (block i))))
  have first : vertex ⟨0,by omega⟩=A 0 := by
    have h : block (⟨0,by omega⟩ : Fin (2*m+1+1))=0 := Fin.ext (by simp [block])
    unfold vertex
    rw [ite_eq_left (by decide : 0%2=0),h,token0]
  have last : vertex (Fin.last (2*m+1))=B 0 := by
    have odd : (Fin.last (2*m+1)).val%2≠0 := by change (2*m+1)%2≠0;omega
    have endStep : Erdos556.next (block (Fin.last (2*m+1)))=0 := by
      apply Fin.ext
      change (((2*m+1)/2)+1)%(m+1)=0
      rw [show (2*m+1)/2=m by omega,Nat.mod_self]
    simp only [vertex,ite_eq_right odd,endStep,token0,reorder_zero]
  refine ⟨⟨vertex,?_,first,last,?_⟩⟩
  · intro i j equality
    have ilo := i.isLt
    have jlo := j.isLt
    by_cases ei : i.val%2=0 <;> by_cases ej : j.val%2=0
    · simp only [vertex,ite_eq_left ei,ite_eq_left ej] at equality
      have equal := congrArg Fin.val (inject (A.injective equality))
      change i.val/2=j.val/2 at equal
      exact Fin.ext (by omega)
    · simp only [vertex,ite_eq_left ei,ite_eq_right ej] at equality
      exact (Set.disjoint_left.mp apart ⟨_,rfl⟩ ⟨_,equality.symm⟩).elim
    · simp only [vertex,ite_eq_right ei,ite_eq_left ej] at equality
      exact (Set.disjoint_left.mp apart ⟨_,equality.symm⟩ ⟨_,rfl⟩).elim
    simp only [vertex,ite_eq_right ei,ite_eq_right ej] at equality
    have same := congrArg Fin.val (next_injective _ (inject (ordered (B.injective equality))))
    change i.val/2=j.val/2 at same
    exact Fin.ext (by omega)
  intro i
  have nextVal : i.succ.val=i.castSucc.val+1 := rfl
  have prevVal : i.castSucc.val=i.val := rfl
  have within := i.isLt
  by_cases even : i.castSucc.val%2=0
  · have odd : i.succ.val%2≠0 := by omega
    have same : block i.succ=block i.castSucc := Fin.ext (by change i.succ.val/2=i.castSucc.val/2;omega)
    simp only [vertex,ite_eq_left even,ite_eq_right odd,same]
    exact arcs _
  have nextEven : i.succ.val%2=0 := by omega
  have advance : Erdos556.next (block i.castSucc)=block i.succ := by
    apply Fin.ext
    change (i.castSucc.val/2+1)%(m+1)=i.succ.val/2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have other : token (block i.succ)≠0 := by
    intro h
    have z := inject (h.trans token0.symm)
    have val := congrArg Fin.val z
    change i.succ.val/2=0 at val
    omega
  simp only [vertex,ite_eq_right even,ite_eq_left nextEven,advance]
  exact (relation G).symmetric (inner _ other)

#print axioms from_zero
end Erdos556External.C13BrandtPrescribedBipartite
