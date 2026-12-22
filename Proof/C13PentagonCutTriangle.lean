module
public meta import Lean.PrivateName
import all C13LatePentagonWindowEdges

/-! Christian Hissibini, private. For three disjoint pentagons, a double
contact followed by a contact into a third pentagon splices a physical
thirteen-cycle when the opposite cut has five edges. -/
namespace Erdos556External.C13PentagonCutTriangle

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13PentagonAlignment (pair)
open C13PathsOnDisjointSets (connect closes)
open C13RimCutContacts (count symmetric)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "pentagonPair%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonEightContacts name.getId))

abbrev Apart {n : Nat} {G : Graph n} (P Q : Rim G 5) :=
  Disjoint (Set.range P.vertices) (Set.range Q.vertices)

private abbrev Arc (a b : Fin 5) (l : Nat) :=
  cycleStep a l=b ∨ cycleStep b l=a

private theorem arc_choice :
    ∀ a u v w : Fin 5,u≠a → v≠w →
      ∃ x∈pair a,∃ l k : Fin 5,Arc x u l.val ∧ Arc v w k.val ∧ l.val+k.val=6 := by
  decide +kernel

private theorem four_arc : ∀ i j : Fin 5,Arc i j 1 → Arc j i 4 := by decide +kernel

private theorem row_cap {n : Nat} (G : Graph n) (Q R : Rim G 5)
    (short : MissingShorterOdd G 5) (apart : Apart Q R) (i : Fin 5) :
    (touches R (Q.vertices i)).card≤2 :=
  at_most_two_contacts G R (by decide) (by decide) short _ fun j eq =>
    Set.disjoint_left.mp apart ⟨i,rfl⟩ ⟨j,eq⟩

private theorem choose_cut {n : Nat} (G : Graph n) (Q R : Rim G 5)
    (short : MissingShorterOdd G 5) (apart : Apart Q R) (a b : Fin 5) (wide : 5≤count Q R) :
    ∃ u v : Fin 5,u≠a ∧ v≠b ∧ (relation G).Adj (Q.vertices u) (R.vertices v) := by
  classical
  by_contra! covered
  let fee (u : Fin 5) : Nat := (if u=a then 2 else 0)+(if u∈touches Q (R.vertices b) then 1 else 0)
  have pay (u : Fin 5) : (touches R (Q.vertices u)).card≤fee u := by
    by_cases eq : u=a
    · simpa [fee,eq] using (row_cap G Q R short apart u).trans (Nat.le_add_right 2
        (if u∈touches Q (R.vertices b) then 1 else 0))
    have one (v : Fin 5) (hv : v∈touches R (Q.vertices u)) : v=b :=
      by by_contra h; exact covered u v eq h ((relation G).symmetric ((touches_iff R _ _).mp hv))
    by_cases adj : u∈touches Q (R.vertices b)
    · have sub : touches R (Q.vertices u)⊆{b} := fun v hv=>Finset.mem_singleton.mpr (one v hv)
      simpa [fee,eq,adj] using (Finset.card_le_card sub)
    have none : touches R (Q.vertices u)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      rw [one v hv] at hv
      exact adj ((touches_iff Q _ _).mpr ((relation G).symmetric ((touches_iff R _ _).mp hv)))
    simp [fee,eq,adj,none]
  have bill := Finset.sum_le_sum (s:=Finset.univ) (fun u _=>pay u)
  have tally : (∑ u : Fin 5,fee u)=2+(touches Q (R.vertices b)).card := by
    unfold fee
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
    rw [show (Finset.univ : Finset (Fin 5)).filter (fun u=>u=a)={a} by ext u;simp,
        show (Finset.univ : Finset (Fin 5)).filter (fun u=>u∈touches Q (R.vertices b))=
          touches Q (R.vertices b) by ext u;simp]
    simp
  rw [tally] at bill
  change count Q R≤_ at bill
  have cap := row_cap G R Q short apart.symm b
  omega

theorem splice {n : Nat} (G : Graph n) (P Q R : Rim G 5)
    (short : MissingShorterOdd G 5) (pq : Apart P Q) (pr : Apart P R) (qr : Apart Q R)
    {i j : Fin 5} (adjacent : Arc i j 1)
    (double : (touches Q (P.vertices i)).card=2)
    (single : 0<(touches R (P.vertices j)).card) (wide : 5≤count Q R) :
    G.ContainsCycle 13 := by
  have fresh : outside Q (P.vertices i) :=
    fun a eq=>Set.disjoint_left.mp pq ⟨i,rfl⟩ ⟨a,eq⟩
  obtain ⟨a,pa⟩ := (pentagonPair% Erdos556External.C13PentagonEightContacts.row_pair)
    G Q short fresh double
  obtain ⟨b,hb⟩ := Finset.card_pos.mp single
  obtain ⟨u,v,ua,vb,uv⟩ := choose_cut G Q R short qr a b wide
  obtain ⟨x,hx,l,k,left,right,total⟩ := arc_choice a u v b ua vb
  obtain ⟨L⟩ := C13PathsOnDisjointSets.rim G Q l.isLt left
  obtain ⟨M⟩ := C13PathsOnDisjointSets.rim G R k.isLt right
  obtain ⟨N⟩ := C13PathsOnDisjointSets.rim G P (by decide : 4<5) (four_arc i j adjacent)
  have together : Disjoint (Set.range Q.vertices∪Set.range R.vertices) (Set.range P.vertices) :=
    Set.disjoint_union_left.mpr ⟨pq.symm,pr.symm⟩
  let route := connect (connect L M qr uv) N together ((touches_iff R _ _).mp hb)
  have edge : (relation G).Adj (P.vertices i) (Q.vertices x) :=
    (relation G).symmetric ((touches_iff Q _ _).mp (pa ▸ hx))
  have exactSize : l.val+1+k.val+1+4+1=13 := by omega
  simpa only [exactSize] using (closes G route edge)

private theorem nearby :
    ∀ A B : Finset (Fin 5),2≤A.card → 3≤B.card → ∃ i∈A,∃ j∈B,Arc i j 1 := by decide +kernel

private theorem at_most_three :
    ∀ (i : Fin 5) (B : Finset (Fin 5)),(∀ j∈B,¬Arc i j 1) → B.card≤3 := by decide +kernel

private def active {n : Nat} {G : Graph n} (P Q : Rim G 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun i=>0<(touches Q (P.vertices i)).card)

private def doubled {n : Nat} {G : Graph n} (P Q : Rim G 5) : Finset (Fin 5) :=
  Finset.univ.filter (fun i=>(touches Q (P.vertices i)).card=2)

private theorem charge {n : Nat} (G : Graph n) (P Q : Rim G 5)
    (short : MissingShorterOdd G 5) (pq : Apart P Q) :
    count P Q≤(active P Q).card+(doubled P Q).card ∧ count P Q≤2*(active P Q).card := by
  classical
  let f (i : Fin 5) := (touches Q (P.vertices i)).card
  have row (i : Fin 5) := row_cap G P Q short pq i
  have cap (i : Fin 5) : f i≤(if 0<f i then 1 else 0)+(if f i=2 then 1 else 0) := by
    have h := row i
    change f i≤2 at h
    split <;> split <;> omega
  have first := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>cap i)
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at first
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at first
  have subtotal : (∑ i,f i)=∑ i∈active P Q,f i := by
    rw [active,Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _=>by
      change f i=(if 0<f i then f i else 0)
      split <;> omega)
  have covered := Finset.sum_le_sum (s:=active P Q) (fun i _=>row i)
  rw [←subtotal,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at covered
  exact ⟨first,covered⟩

theorem loaded {n : Nat} (G : Graph n) (P Q R : Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (pq : Apart P Q) (pr : Apart P R) (qr : Apart Q R)
    (right : 5≤count P R) (other : 5≤count Q R) : count P Q≤5 := by
  classical
  by_contra! heavy
  have ⟨pa,twiceA⟩ := charge G P Q short pq
  have ⟨pb,twiceB⟩ := charge G P R short pr
  have aMax : (active P Q).card≤5 := by simpa using Finset.card_le_univ (active P Q)
  have double : 0<(doubled P Q).card := by omega
  have separated (i : Fin 5) (hi : i∈doubled P Q) (j : Fin 5) (hj : j∈active P R) : ¬Arc i j 1 :=
    fun near=>avoid (splice G P Q R short pq pr qr near
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 other)
  by_cases many : 2≤(doubled P Q).card
  · obtain ⟨i,hi,j,hj,near⟩ := nearby (doubled P Q) (active P R) many (by omega)
    exact separated i hi j hj near
  obtain ⟨i,hi⟩ := Finset.card_pos.mp double
  have bMax := at_most_three i (active P R) (fun j hj=>separated i hi j hj)
  obtain ⟨u,hu,v,hv,near⟩ := nearby (doubled P R) (active P Q) (by omega) (by omega)
  have reverse : 5≤count R Q := by rwa [symmetric]
  exact avoid (splice G P R Q short pr pq qr.symm near
    (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 reverse)

#print axioms splice
#print axioms loaded
end Erdos556External.C13PentagonCutTriangle
