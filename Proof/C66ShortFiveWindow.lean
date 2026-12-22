module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import Lean

/-! Private Erdős #556 collaboration under Christian Hissibini.
Save one incidence in the five-edge detour. If the first four
vertices are universal within the detour, one interior swap can
move a heavy contact out of the four-row window. -/
namespace Erdos556External.C66ShortFiveWindow

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open scoped Classical BigOperators
universe u
set_option autoImplicit false

macro "familyFiveFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem sum_six (f : Fin 6 → Nat) :
    (∑ i,f i) = f 0+f 1+f 2+f 3+f 4+f 5 := by
  have all : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide
  rw [all]
  simp only [Finset.sum_insert (by decide : (0:Fin 6)∉({1,2,3,4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (1:Fin 6)∉({2,3,4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (2:Fin 6)∉({3,4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (3:Fin 6)∉({4,5}:Finset (Fin 6))),
    Finset.sum_insert (by decide : (4:Fin 6)∉({5}:Finset (Fin 6))),
    Finset.sum_singleton,Nat.add_assoc]

private theorem each {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 6) (i : Fin 6) :
    contacts Q (Q.vertex i)≤5 :=
  contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q i

private theorem missing {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 6) (i j : Fin 6)
    (different : i≠j) (absent : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)≤4 := by
  classical
  let s := (Finset.univ : Finset (Fin 6)).filter (fun t=>G.Adj (Q.vertex i) (Q.vertex t))
  have same : contacts Q (Q.vertex i)=s.card := by
    unfold contacts
    exact Fintype.card_of_subtype _ (fun _=>by simp [s])
  have includes : s ⊆ ((Finset.univ : Finset (Fin 6)).erase i).erase j := by
    intro t ht
    have edge := (Finset.mem_filter.mp ht).2
    have one : t≠i := fun h=>G.irrefl (h ▸ edge)
    have two : t≠j := fun h=>absent (h ▸ edge)
    exact Finset.mem_erase.mpr ⟨two,Finset.mem_erase.mpr ⟨one,Finset.mem_univ _⟩⟩
  have cap := Finset.card_le_card includes
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨different.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at cap
  exact same ▸ cap

private def swap_path {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 6)
    (t : Fin 6) (tRoom : t.val<4)
    (wide : ∀ i j : Fin 6,i.val<4 → i≠j → G.Adj (Q.vertex i) (Q.vertex j)) :
    Path G.Adj 6 where
  vertex := Q.vertex ∘ Equiv.swap 1 t
  injective := Q.injective.comp (Equiv.swap 1 t).injective
  step := by
    classical
    intro i
    let e := Equiv.swap (1:Fin 6) t
    let x := i.castSucc
    let y := i.succ
    have distinct : e x≠e y := fun same=>(by
      have eq := congrArg Fin.val (e.injective same)
      change i.val=i.val+1 at eq
      omega)
    have target (r : Fin 6) (change : e r≠r) : (e r).val<4 := by
      by_cases first : r=1
      · subst r
        simpa only [e,Equiv.swap_apply_left] using tRoom
      by_cases last : r=t
      · subst r
        simpa only [e,Equiv.swap_apply_right] using (by decide : (1:Fin 6).val<4)
      exact False.elim (change (Equiv.swap_apply_of_ne_of_ne first last))
    change G.Adj (Q.vertex (e x)) (Q.vertex (e y))
    by_cases a : e x=x
    · by_cases b : e y=y
      · rw [a,b]
        exact Q.step i
      · exact (wide (e y) (e x) (target y b) distinct.symm).symm
    · exact wide (e x) (e y) (target x a) distinct

theorem balance {V : Type u} [Fintype V] {p : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (Q : Path G.Adj 6)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (noStandard : ¬Extends P)
    (pLong : 16≤p) :
    ∃ R : Path G.Adj 6,
      R.vertex 0=Q.vertex 0 ∧ R.vertex 5=Q.vertex 5 ∧
      (∀ i j,P.vertex i≠R.vertex j) ∧
      ∃ h : Nat,∃ room : h+3≤5,
        fourSum (fun r=>contacts P (firstRows R h room r))+
          fourSum (fun r=>contacts R (firstRows R h room r))≤p+23 := by
  classical
  let c (j : Fin 6) := contacts P (Q.vertex j)
  have pref : c 0+c 1+c 2+c 3≤p+4 := by
    let S := Q.window (D:=3) ⟨0,by decide⟩
    have bound := (familyFiveFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _) => edge.symm) P S
      (fun i j=>by simpa only [S,Path.window,Nat.zero_add] using apart i ⟨j.val,by have := j.isLt;omega⟩) noStandard
      (firstRows Q 0 (by decide)) (fun j=>j) (fun _ _ eq=>eq) (fun _=>rfl)
    exact bound
  have windowEnd (R : Path G.Adj 6) (fresh : ∀ i j,P.vertex i≠R.vertex j)
      (startContacts : 3≤contacts P (R.vertex 0)+contacts P (R.vertex 1)) :
      fourSum (fun r=>contacts P (firstRows R 2 (by decide) r))+
        fourSum (fun r=>contacts R (firstRows R 2 (by decide) r))≤p+23 := by
    let a (j : Fin 6) := contacts P (R.vertex j)
    have total := contacts_total G P R fresh noStandard
    have sumR : a 0+a 1+a 2+a 3+a 4+a 5≤p+6 := by
      change (∑ j : Fin 6,a j)≤p+6 at total
      rwa [sum_six] at total
    have f2 := each R 2
    have f3 := each R 3
    have f4 := each R 4
    have f5 := each R 5
    change 3≤a 0+a 1 at startContacts
    change a 2+a 3+a 4+a 5+(contacts R (R.vertex 2)+contacts R (R.vertex 3)+
      contacts R (R.vertex 4)+contacts R (R.vertex 5))≤p+23
    omega
  by_cases firstAll : ∀ i j : Fin 6,i.val<4 → i≠j → G.Adj (Q.vertex i) (Q.vertex j)
  · by_cases enough : 3≤c 0+c 1
    · exact ⟨Q,rfl,rfl,apart,2,by decide,windowEnd Q apart enough⟩
    by_cases cheap : c 0+c 1+c 2+c 3≤p+3
    · refine ⟨Q,rfl,rfl,apart,0,by decide,?_⟩
      have f0 := each Q 0
      have f1 := each Q 1
      have f2 := each Q 2
      have f3 := each Q 3
      change c 0+c 1+c 2+c 3+(contacts Q (Q.vertex 0)+contacts Q (Q.vertex 1)+
        contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3))≤p+23
      omega
    have heavy : ∃ t : Fin 6,1<t.val ∧ t.val<4 ∧ 3≤c t := by
      by_cases two : 3≤c 2
      · exact ⟨2,by decide,by decide,two⟩
      exact ⟨3,by decide,by decide,by omega⟩
    obtain ⟨t,tLow,tHigh,dense⟩ := heavy
    let R := swap_path Q t tHigh firstAll
    have start : R.vertex 0=Q.vertex 0 := by
      have neq : (0:Fin 6)≠t := fun h=>by have a := congrArg Fin.val h;omega
      simp only [R,swap_path,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 6)≠1) neq]
    have finish : R.vertex 5=Q.vertex 5 := by
      have neq : (5:Fin 6)≠t := fun h=>by have a := congrArg Fin.val h;omega
      simp only [R,swap_path,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (5:Fin 6)≠1) neq]
    have fresh (i : Fin (p+1)) (j : Fin 6) : P.vertex i≠R.vertex j :=
      apart i (Equiv.swap 1 t j)
    have initial : 3≤contacts P (R.vertex 0)+contacts P (R.vertex 1) := by
      simp only [R,swap_path,Function.comp_apply,Equiv.swap_apply_left]
      exact dense.trans (Nat.le_add_left _ _)
    exact ⟨R,start,finish,fresh,2,by decide,windowEnd R fresh initial⟩
  · push Not at firstAll
    obtain ⟨i,j,inFirst,distinct,nonedge⟩ := firstAll
    have loss := missing Q i j distinct nonedge
    have f0 := each Q 0
    have f1 := each Q 1
    have f2 := each Q 2
    have f3 := each Q 3
    refine ⟨Q,rfl,rfl,apart,0,by decide,?_⟩
    change c 0+c 1+c 2+c 3+(contacts Q (Q.vertex 0)+contacts Q (Q.vertex 1)+
      contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3))≤p+23
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by
      have count : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
      exact count.imp Fin.ext (Or.imp Fin.ext (Or.imp Fin.ext Fin.ext))) with same|same|same|same <;>
      subst i <;> omega

#print axioms balance

end Erdos556External.C66ShortFiveWindow
