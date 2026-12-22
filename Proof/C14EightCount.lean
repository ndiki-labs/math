module
import all C14EightBookCheck

namespace Erdos556External.C14Eight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension ShortExteriorSplice
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

def denied (d k : Nat) : Prop :=
  (d=3 ∧ (k=1 ∨ k=2 ∨ k=5 ∨ k=6)) ∨ (d=4 ∧ (k=2 ∨ k=3 ∨ k=6 ∨ k=7))
instance (d k : Nat) : Decidable (denied d k) := by unfold denied;infer_instance

def color (t a : Nat) : Fin 3 :=
  if 9≤a then 2
  else if t=9 then (if a=0 ∨ a=4 ∨ a=7 then 0 else 1)
  else if t=10 then (if a=1 ∨ a=4 ∨ a=8 then 0 else 1)
  else ⟨a%3,Nat.mod_lt _ (by decide)⟩

set_option synthInstance.maxSize 2048 in
private theorem palette : ∀ t a b : Fin 11,t=0 ∨ t=9 ∨ t=10 →
    a.val<b.val → color t.val a.val=color t.val b.val →
    (b.val<9 ∧ a.val+3≤b.val ∧ b.val≤a.val+7) ∨
    (t=0 ∧ 9≤b.val) ∨ (t=9 ∧ b.val=10) ∨ (t=10 ∧ (a.val=9 ∨ b.val=9)) ∨
    (t=9 ∧ (denied 3 a.val ∨ denied 3 b.val)) ∨
    (t=10 ∧ (denied 4 a.val ∨ denied 4 b.val)) := by decide +kernel

theorem bound {n : Nat} (small : n≤11) (touch : Fin n→Prop) [DecidablePred touch]
    (split : ∀ a b,touch a→touch b→a.val+3≤b.val→b.val≤a.val+7→b.val<9→False)
    (extra : ∀ a b,touch a→touch b→9≤a.val→b.val<9→denied (a.val-6) b.val→False)
    (once : ∀ a b,touch a→touch b→a.val=9→b.val=10→False) :
    Fintype.card {a : Fin n // touch a}≤3 := by
  classical
  let A := {a : Fin n // touch a}
  let seen (x : Nat) := ∃ a : A,a.val.val=x
  obtain ⟨t,caseT⟩ : ∃ t : Fin 11,(t=0 ∧ ¬seen 9 ∧ ¬seen 10) ∨ (t=9 ∧ seen 9 ∧ ¬seen 10) ∨
      (t=10 ∧ seen 10 ∧ ¬seen 9) := by
    by_cases nine : seen 9
    · refine ⟨9,.inr (.inl ⟨rfl,nine,?_⟩)⟩
      obtain ⟨a,ha⟩ := nine
      rintro ⟨b,hb⟩
      exact once _ _ a.property b.property ha hb
    by_cases ten : seen 10
    · exact ⟨10,.inr (.inr ⟨rfl,ten,nine⟩)⟩
    exact ⟨0,.inl ⟨rfl,nine,ten⟩⟩
  have choices : t=0 ∨ t=9 ∨ t=10 := by
    rcases caseT with h|h|h
    · exact .inl h.1
    · exact .inr (.inl h.1)
    exact .inr (.inr h.1)
  let paint (a : A) := color t.val a.val.val
  have separate (a b : A) (before : a.val.val<b.val.val) (same : paint a=paint b) : False := by
    have endB : b.val.val<11 := lt_of_lt_of_le b.val.isLt small
    have avoid (d : Nat) (lit : seen (d+6)) (z : A) (bad : denied d z.val.val) : False := by
      obtain ⟨k,hk⟩ := lit
      refine extra k.val z.val k.property z.property (by unfold denied at bad;omega) ?_ ?_
      · unfold denied at bad
        omega
      rwa [hk,Nat.add_sub_cancel]
    have off := palette t ⟨a.val.val,by omega⟩ ⟨b.val.val,endB⟩ choices before same
    dsimp only at off
    rcases off with ⟨lt,lo,hi⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩|⟨h,r⟩
    · exact split _ _ a.property b.property lo hi lt
    · have none : ¬seen 9 ∧ ¬seen 10 := by rcases caseT with c|c|c <;> first | exact c.2 | omega
      by_cases k : b.val.val=9
      · exact none.1 ⟨b,k⟩
      exact none.2 ⟨b,by omega⟩
    · have none : ¬seen 10 := by rcases caseT with c|c|c <;> first | exact c.2.2 | omega
      exact none ⟨b,r⟩
    · have none : ¬seen 9 := by rcases caseT with c|c|c <;> first | exact c.2.2 | omega
      exact r.elim (fun ha=>none ⟨a,ha⟩) (fun hb=>none ⟨b,hb⟩)
    · have lit : seen 9 := by rcases caseT with c|c|c <;> first | exact c.2.1 | omega
      exact r.elim (avoid 3 lit a) (avoid 3 lit b)
    have lit : seen 10 := by rcases caseT with c|c|c <;> first | exact c.2.1 | omega
    exact r.elim (avoid 4 lit a) (avoid 4 lit b)
  have inj : Function.Injective paint := by
    intro a b same
    by_cases left : a.val.val<b.val.val
    · exact (separate a b left same).elim
    by_cases right : b.val.val<a.val.val
    · exact (separate b a right same.symm).elim
    exact Subtype.ext (Fin.ext (by omega))
  exact (Fintype.card_le_of_injective paint inj).trans_eq (Fintype.card_fin _)

open scoped Classical

theorem total {V : Type u} [Fintype V] {p n δ budget : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (8+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (F : Nat→V)
    (onP : ∀ a : Fin (p+1),F a.val=P.vertex a)
    (onQ : ∀ b : Fin 9,F (p+1+b.val)=Q.vertex b)
    (W : Fin n→V)
    (inner : (∑ a : Fin n,Fintype.card {b : Fin (p+10) // G.Adj (W a) (F b.val)})≤budget)
    (outer : ∀ z : ThreeSegmentFan.Exterior P Q apart,Fintype.card {a : Fin n // G.Adj (W a) z.val.val}≤3) :
    n*δ+3*(p+10)≤budget+3*Fintype.card V := by
  classical
  let Z := ThreeSegmentFan.Exterior P Q apart
  let inside (a : Fin n) := {b : Fin (p+10) // G.Adj (W a) (F b.val)}
  let sees (a : Fin n) (z : Z) := G.Adj (W a) z.val.val
  let outside (a : Fin n) := {z : Z // sees a z}
  have each (a : Fin n) : δ≤Fintype.card (inside a)+Fintype.card (outside a) := by
    let send : (inside a ⊕ outside a)→{v : V // G.Adj (W a) v}
      | .inl b=>⟨F b.val.val,b.property⟩
      | .inr z=>⟨z.val.val.val,z.property⟩
    have onto : Function.Surjective send := by
      rintro ⟨x,hx⟩
      by_cases hp : ∃ j,P.vertex j=x
      · obtain ⟨j,rfl⟩ := hp
        let b : Fin (p+10) := ⟨j.val,by omega⟩
        refine ⟨.inl ⟨b,?_⟩,?_⟩
        · change G.Adj (W a) (F j.val)
          rwa [onP]
        exact Subtype.ext (onP j)
      by_cases hq : ∃ j,Q.vertex j=x
      · obtain ⟨j,rfl⟩ := hq
        let b : Fin (p+10) := ⟨p+1+j.val,by omega⟩
        refine ⟨.inl ⟨b,?_⟩,?_⟩
        · change G.Adj (W a) (F (p+1+j.val))
          rwa [onQ]
        exact Subtype.ext (onQ j)
      let z : Z := ⟨⟨x,fun j e=>hp ⟨j,e⟩⟩,fun j e=>hq ⟨j,congrArg Subtype.val e⟩⟩
      exact ⟨.inr ⟨z,hx⟩,rfl⟩
    have card := Fintype.card_le_of_surjective send onto
    rw [Fintype.card_sum] at card
    exact (minimum _).trans card
  let A := Σ a : Fin n,{z : Z // sees a z}
  let B := Σ z : Z,{a : Fin n // sees a z}
  let swap : A ≃ B :=
    ⟨fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,fun x=>⟨x.2.val,⟨x.1,x.2.property⟩⟩,
      fun _=>rfl,fun _=>rfl⟩
  have count := Fintype.card_congr swap
  dsimp only [A,B] at count
  rw [Fintype.card_sigma,Fintype.card_sigma] at count
  have sumZ := Finset.sum_le_sum (s:=(Finset.univ : Finset Z)) (fun z _=>outer z)
  rw [←count,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sumZ
  have rows := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin n))) (fun a _=>each a)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at rows
  have order := Even47DetourIncidence.split_order G P Q apart
  change Fintype.card V=p+8+2+Fintype.card Z at order
  have paid : n*δ≤budget+Fintype.card Z*3 := rows.trans (Nat.add_le_add inner sumZ)
  omega

#print axioms bound
#print axioms total
end Erdos556External.C14Eight
