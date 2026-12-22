module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean

/-! Private Erdős #556 collaboration under Christian Hissibini.
For six-edge detours a nonedge costs two incidences across the
first and last windows. On a complete support reorder to omit
the middle contact and one further contact from a window. -/
namespace Erdos556External.C64ShortSixWindow

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open Even47DetourIncidence
open Finset
open scoped Classical BigOperators
universe u
set_option autoImplicit false

macro "sixWindowFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem sum_seven (f : Fin 7 → Nat) :
    (∑ i,f i) = f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  have all : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  rw [all]
  simp only [Finset.sum_insert (by decide : (0:Fin 7)∉({1,2,3,4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (1:Fin 7)∉({2,3,4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (2:Fin 7)∉({3,4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (3:Fin 7)∉({4,5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (4:Fin 7)∉({5,6}:Finset (Fin 7))),
    Finset.sum_insert (by decide : (5:Fin 7)∉({6}:Finset (Fin 7))),
    Finset.sum_singleton,Nat.add_assoc]


private def listing (t : Fin 7) : Fin 7 → Fin 7 :=
  match t.val with
  | 0 => fun i=>match i.val with | 0=>0 | 1=>3 | 2=>2 | 3=>1 | 4=>4 | 5=>5 | _=>6
  | 1 => fun i=>match i.val with | 0=>0 | 1=>3 | 2=>1 | 3=>2 | 4=>4 | 5=>5 | _=>6
  | 2 => fun i=>match i.val with | 0=>0 | 1=>3 | 2=>2 | 3=>1 | 4=>4 | 5=>5 | _=>6
  | 3 => fun i=>match i.val with | 0=>0 | 1=>3 | 2=>2 | 3=>1 | 4=>4 | 5=>5 | _=>6
  | 4 => fun i=>match i.val with | 0=>0 | 1=>3 | 2=>4 | 3=>1 | 4=>2 | 5=>5 | _=>6
  | 5 => fun i=>match i.val with | 0=>0 | 1=>3 | 2=>5 | 3=>1 | 4=>2 | 5=>4 | _=>6
  | _ => fun i=>match i.val with | 0=>0 | 1=>1 | 2=>2 | 3=>5 | 4=>4 | 5=>3 | _=>6

private theorem listing_ok :
    ∀ t : Fin 7,t≠3 →
      (listing t) 0=0 ∧ (listing t) 6=6 ∧ Function.Injective (listing t) ∧
      (((listing t) 1=3 ∧ (t=0 ∨ (listing t) 2=t)) ∨
        ((listing t) 5=3 ∧ t=6)) := by decide +kernel

private theorem degree_bound {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 7) (i : Fin 7) :
    contacts Q (Q.vertex i)≤6 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q i

private theorem loss {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 7) {i j : Fin 7}
    (distinct : i≠j) (absent : ¬G.Adj (Q.vertex i) (Q.vertex j)) : contacts Q (Q.vertex i)≤5 := by
  classical
  let S := univ.filter (fun k : Fin 7 => G.Adj (Q.vertex i) (Q.vertex k))
  have same : contacts Q (Q.vertex i)=S.card :=
    (sixWindowFact% Erdos556External.TwoPathExtension.filter_card) _
  have included : S ⊆ (univ.erase i).erase j := by
    intro t ht
    have edge := (mem_filter.mp ht).2
    have noI : t≠i := fun eq => G.irrefl (eq ▸ edge)
    have noJ : t≠j := fun eq => absent (eq ▸ edge)
    exact mem_erase.mpr ⟨noJ,mem_erase.mpr ⟨noI,mem_univ _⟩⟩
  have limit := card_le_card included
  rw [card_erase_of_mem (mem_erase.mpr ⟨distinct.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at limit
  exact same ▸ limit

private theorem full_loss {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 7) {i j : Fin 7}
    (distinct : i≠j) (absent : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    (∑ k : Fin 7,contacts Q (Q.vertex k))≤40 := by
  classical
  let N := (Finset.univ.erase i).erase j
  let deg (t : Fin 7) := contacts Q (Q.vertex t)
  have one := loss Q distinct absent
  have two := loss Q distinct.symm (fun e=>absent e.symm)
  have nCount : N.card=5 := by
    unfold N
    rw [card_erase_of_mem (mem_erase.mpr ⟨distinct.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have sumBound : (∑ t∈N,deg t)≤30 := by
    have bound := Finset.sum_le_sum (s:=N) (fun (k : Fin 7) _=>degree_bound Q k)
    rwa [Finset.sum_const_nat (fun _ _=>rfl),nCount] at bound
  have sum1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 7)) deg (mem_univ i)
  have sum2 := Finset.sum_erase_add (Finset.univ.erase i) deg (mem_erase.mpr ⟨distinct.symm,mem_univ _⟩)
  change (∑ t∈N,deg t)+deg j=∑ t∈Finset.univ.erase i,deg t at sum2
  change deg i≤5 at one
  change deg j≤5 at two
  change (∑ t,deg t)≤40
  omega

private theorem local_degree {V : Type u} {G : SimpleGraph V} (Q : Path G.Adj 7)
    (h : Nat) (room : h+3≤6) :
    fourSum (fun r=>contacts Q (firstRows Q h room r))≤24 := by
  have d (r : Fin 4) : contacts Q (firstRows Q h room r) ≤ 6 :=
    degree_bound Q ⟨h+r.val,by have := r.isLt;omega⟩
  have a := d 0
  have b := d 1
  have c := d 2
  have e := d 3
  change contacts Q (firstRows Q h room 0)+contacts Q (firstRows Q h room 1)+
    contacts Q (firstRows Q h room 2)+contacts Q (firstRows Q h room 3)≤24
  omega

theorem balance {V : Type u} [Fintype V] {p : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1)) (Q : Path G.Adj 7)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (noStandard : ¬Extends P)
    (long : 14≤p) :
    ∃ R : Path G.Adj 7,
      R.vertex 0=Q.vertex 0 ∧ R.vertex 6=Q.vertex 6 ∧ (∀ i j,P.vertex i≠R.vertex j) ∧
      ∃ h : Nat,∃ room : h+3≤6,
        fourSum (fun r=>contacts P (firstRows R h room r))+
          fourSum (fun r=>contacts R (firstRows R h room r))≤p+23 := by
  classical
  let c (j : Fin 7) := contacts P (Q.vertex j)
  let d (j : Fin 7) := contacts Q (Q.vertex j)
  by_cases early : fourSum (fun r=>contacts P (firstRows Q 0 (by decide) r))+
      fourSum (fun r=>contacts Q (firstRows Q 0 (by decide) r))≤p+23
  · exact ⟨Q,rfl,rfl,apart,0,by decide,early⟩
  by_cases late : fourSum (fun r=>contacts P (firstRows Q 3 (by decide) r))+
      fourSum (fun r=>contacts Q (firstRows Q 3 (by decide) r))≤p+23
  · exact ⟨Q,rfl,rfl,apart,3,by decide,late⟩
  change ¬(c 0+c 1+c 2+c 3+(d 0+d 1+d 2+d 3)≤p+23) at early
  change ¬(c 3+c 4+c 5+c 6+(d 3+d 4+d 5+d 6)≤p+23) at late
  have total := contacts_total G P Q apart noStandard
  change (∑ j : Fin 7,c j)≤p+7 at total
  rw [sum_seven] at total
  have overlap : 2*c 3≤p+2 :=
    BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex 3) (fun i=>apart i 3)
  have qOverlap : d 3≤6 := degree_bound Q 3
  have complete : ∀ i j : Fin 7,i≠j → G.Adj (Q.vertex i) (Q.vertex j) := by
    intro i j diff
    by_contra no
    have budget := full_loss Q diff no
    change (∑ k : Fin 7,d k)≤40 at budget
    rw [sum_seven] at budget
    omega
  have qFront : d 0+d 1+d 2+d 3≤24 := local_degree Q 0 (by decide)
  have qBack : d 3+d 4+d 5+d 6≤24 := local_degree Q 3 (by decide)
  have front : p≤c 0+c 1+c 2+c 3 := by omega
  have center : 7≤c 3 := by omega
  have chooseExtra : ∃ t : Fin 7,t≠3 ∧ 8≤c 3+c t := by
    by_cases ample : 8≤c 3
    · exact ⟨0,by decide,by omega⟩
    by_cases c0 : 1≤c 0
    · exact ⟨0,by decide,by omega⟩
    by_cases c1 : 1≤c 1
    · exact ⟨1,by decide,by omega⟩
    exact ⟨2,by decide,by omega⟩
  obtain ⟨t,diff,charges⟩ := chooseExtra
  obtain ⟨start,finish,injective,shape⟩ := listing_ok t diff
  let R : Path G.Adj 7 :=
    ⟨Q.vertex ∘ listing t,Q.injective.comp injective,fun i=>complete _ _ (by
      intro eq
      have values := congrArg Fin.val (injective eq)
      change i.val=i.val+1 at values
      omega)⟩
  have onStart : R.vertex 0=Q.vertex 0 := congrArg Q.vertex start
  have onEnd : R.vertex 6=Q.vertex 6 := congrArg Q.vertex finish
  have fresh (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠R.vertex j := apart i (listing t j)
  let b (j : Fin 7) := contacts P (R.vertex j)
  have paidR := contacts_total G P R fresh noStandard
  change (∑ k : Fin 7,b k)≤p+7 at paidR
  rw [sum_seven] at paidR
  rcases shape with ⟨inOne,tZero|inTwo⟩|⟨inFive,tSix⟩
  · have omitted : 8≤b 1+b 0 := by
      change 8≤c (listing t 1)+c (listing t 0)
      rwa [inOne,start,←tZero]
    refine ⟨R,onStart,onEnd,fresh,3,by decide,?_⟩
    have stock := local_degree R 3 (by decide)
    change b 3+b 4+b 5+b 6+fourSum (fun r=>contacts R (firstRows R 3 (by decide) r))≤p+23
    omega
  · have omitted : 8≤b 1+b 2 := by
      change 8≤c (listing t 1)+c (listing t 2)
      rwa [inOne,inTwo]
    refine ⟨R,onStart,onEnd,fresh,3,by decide,?_⟩
    have stock := local_degree R 3 (by decide)
    change b 3+b 4+b 5+b 6+fourSum (fun r=>contacts R (firstRows R 3 (by decide) r))≤p+23
    omega
  · have omitted : 8≤b 5+b 6 := by
      change 8≤c (listing t 5)+c (listing t 6)
      rwa [inFive,finish,←tSix]
    refine ⟨R,onStart,onEnd,fresh,0,by decide,?_⟩
    have stock := local_degree R 0 (by decide)
    change b 0+b 1+b 2+b 3+fourSum (fun r=>contacts R (firstRows R 0 (by decide) r))≤p+23
    omega

#print axioms balance

end Erdos556External.C64ShortSixWindow
