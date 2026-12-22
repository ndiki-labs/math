module
import all C16Attach
import all C16Charge

namespace Erdos556External.C16Inner
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C16Shift C16Charge C16Rows
open C18ShiftCharge (Coordinates Fee)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u

def eligibleInner {q : Nat} (x : Fin q × Fin q) : Bool := decide (x.2.val+1<q)

def fee {q : Nat} (x : Fin q × Fin q) : Coordinates q q :=
  (⟨min (x.1.val+1) x.2.val,lt_of_le_of_lt (min_le_right _ _) x.2.isLt⟩,
   ⟨min (x.2.val+2) q,by omega⟩)

def allowed {q : Nat} (x : Coordinates q q) : Bool :=
  if x.1.val+1<q then decide (x.1.val+1≠x.2.val)
  else decide (x.2.val=0 ∨ x.2.val=q)

theorem mid {V : Type u} {p q : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (z : Exterior P Q apart) (i : Fin q) (inside : i.val+1<q) :
    vertex z (middle i)=Q.vertex i.succ := by
  rw [←base z i.succ]
  apply congrArg (vertex z)
  unfold middle
  rw [dite_eq_left inside]
  exact Fin.ext rfl

theorem top {V : Type u} {p q : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj (q+1)} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (z : Exterior P Q apart) (i : Fin q) (high : ¬i.val+1<q) :
    vertex z (middle i)=z.val.val := by
  unfold middle
  rw [dite_eq_right high,final]

private theorem omitOne {Z : Type u} [Fintype Z] (z : Z) (active : Z→Prop)
    (yes : ∀ y,active y ↔ y≠z) : Fintype.card {y : Z // active y}+1=Fintype.card Z := by
  classical
  let toZ : Option {y : Z // active y} → Z := fun x=>match x with
    | none=>z
    | some w=>w.val
  let back (y : Z) : Option {y : Z // active y} :=
    if h:y=z then none else some ⟨y,(yes y).mpr h⟩
  have left : Function.LeftInverse back toZ := by
    intro x
    cases x with
    | none => simp [toZ,back]
    | some w => simp [toZ,back,(yes w.val).mp w.property]
  have right : Function.RightInverse back toZ := by
    intro y
    by_cases eq : y=z
    · simp [back,eq,toZ]
    simp [back,eq,toZ]
  rw [←Fintype.card_option]
  exact Fintype.card_congr ⟨toZ,back,left,right⟩

theorem total {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (lo : 5≤q) (hi : q≤6) (minimum : ∀ x,δ≤degree G.Adj x)
    (detour : ¬OutsideExtension P Q) (missing : ¬Target (G:=G) P Q apart)
    (z : Exterior P Q apart) (clean : C16Shift.Pure z)
    (a b : Index q) (shape : C16Attach.distinguished a b) (chord : G.Adj (Q.vertex a) (Q.vertex b)) :
    q*δ+1 ≤ (∑ i : Fin q,contacts P (vertex z (middle i)))+
      Fintype.card (Exterior P Q apart) + ((q-1)*q+2) := by
  classical
  let Z := Exterior P Q apart
  let W (i : Fin q) := vertex z (middle i)
  let line (i : Fin q) (y : Z) := G.Adj (W i) y.val.val
  have cost : Payable (k:=q) (q:=q) eligibleInner fee allowed := by
    rcases (show q=5 ∨ q=6 by omega) with rfl|rfl <;> decide +kernel
  have count : Fintype.card {x : Coordinates q q // allowed x=true}=(q-1)*q+2 := by
    rcases (show q=5 ∨ q=6 by omega) with rfl|rfl <;> decide +kernel
  have admissible (i : Fin q) (j : Index q) (edge : G.Adj (W i) (Q.vertex j)) : allowed (i,j)=true := by
    unfold W at edge
    change (if i.val+1<q then decide (i.val+1≠j.val) else decide (j.val=0 ∨ j.val=q))=true
    split_ifs with inside
    · rw [mid z i inside] at edge
      apply decide_eq_true
      intro same
      rw [show i.succ=j from Fin.ext same] at edge
      exact G.irrefl edge
    rw [top z i inside] at edge
    apply decide_eq_true
    by_contra! bad
    exact clean.2.2 j (by omega) (by have:=j.isLt;omega) edge.symm
  have used (i : Fin q) (y : Z) (edge : line i y) : y≠z := by
    intro eq
    subst y
    unfold line W at edge
    by_cases inside : i.val+1<q
    · rw [mid z i inside] at edge
      exact clean.2.2 i.succ (by simp) inside edge
    rw [top z i inside] at edge
    exact G.irrefl edge
  have okay (i j : Fin q) (lt : i<j) (y : Z) (left : line i y) (right : line j y) :
      eligibleInner (i,j)=true := by
    change decide (j.val+1<q)=true
    apply decide_eq_true
    by_contra high
    have early : i.val+1<q := by have:=j.isLt;omega
    unfold line W at left right
    rw [mid z i early] at left
    rw [top z j high] at right
    exact C16Attach.separate G P Q apart detour z y clean i.succ a b (by simp) early shape chord left right
  have ready (y : Z) : ∃ r : Fin q,∀ i,line i y →
      line r y ∧ (r < i → eligibleInner (r,i)=true) ∧ (i<r → eligibleInner (i,r)=true) := by
    by_cases has : ∃ r,line r y
    · obtain ⟨r,hit⟩ := has
      exact ⟨r,fun i incident=>⟨hit,fun lt=>okay _ _ lt _ hit incident,fun lt=>okay _ _ lt _ incident hit⟩⟩
    exact ⟨⟨0,by omega⟩,fun i hit=>(has ⟨i,hit⟩).elim⟩
  have shifted (i j : Fin q) (lt : i<j) (ok : eligibleInner (i,j)=true) (y : Z)
      (left : line i y) (right : line j y) :
      ¬G.Adj (W (fee (i,j)).1) (Q.vertex (fee (i,j)).2) := by
    have late : j.val+1<q := of_decide_eq_true ok
    have early : i.val+1<q := by omega
    unfold line W at left right
    rw [mid z i early] at left
    rw [mid z j late] at right
    have absent := C16Shift.charged lo hi detour i.succ j.succ (Nat.succ_lt_succ (show i.val < j.val from lt)) y left right
    have bound : (fee (i,j)).1.val+1<q := by simp only [fee,Fin.val_mk];omega
    have ix : (fee (i,j)).1.succ=(cycleFee (i.succ,j.succ)).1 := by
      apply Fin.ext
      simp only [fee,cycleFee,Fin.val_succ,ite_eq_left late,Fin.val_mk,Nat.mod_eq_of_lt
        (show i.val+1+1<q+1 by omega)]
      omega
    have jx : (fee (i,j)).2=(cycleFee (i.succ,j.succ)).2 := by
      apply Fin.ext
      simp only [fee,cycleFee,Fin.val_succ,ite_eq_left late,Fin.val_mk,Nat.mod_eq_of_lt
        (show j.val+1+1<q+1 by omega)]
      omega
    unfold W
    rwa [mid z _ bound,ix,jx]
  have once (i j : Fin q) (lt : i<j) (ok : eligibleInner (i,j)=true) (x y : Z)
      (ix : line i x) (jx : line j x) (iy : line i y) (jy : line j y) : x=y := by
    have late : j.val+1<q := of_decide_eq_true ok
    have early : i.val+1<q := by omega
    unfold line W at ix jx iy jy
    rw [mid z i early] at ix iy
    rw [mid z j late] at jx jy
    exact C16Shift.unique detour missing i.succ j.succ (Nat.succ_lt_succ (show i.val < j.val from lt)) (decide_eq_true (Or.inr late)) x y ix jx iy jy
  have pay := bill G P Q apart minimum W (fun i j=>outside z j (middle i)) (fun y=>y≠z)
    eligibleInner fee allowed cost admissible used ready shifted once
  rw [count] at pay
  have omitted := omitOne z (fun y=>y≠z) (fun _=>Iff.rfl)
  change q*δ+1≤(∑ i : Fin q,contacts P (W i))+Fintype.card (Exterior P Q apart)+((q-1)*q+2)
  omega

#print axioms total
end Erdos556External.C16Inner
