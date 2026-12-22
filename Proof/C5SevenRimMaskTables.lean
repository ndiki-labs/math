module
import all C5SevenRimMaskCertificate

/-! Christian Hissibini, private. Exact coverage of the shore profiles
using cached colour-geometry tables and small checked arithmetic bounds. -/
namespace Erdos556External.C5SevenRimMaskTables

open C5SevenRimProfiles C5SevenRimMaskCertificate
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def deck : List (Nat×List Bool) :=
   [(0, [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true]),
   (1, [true, false, true, false, true, true, false, true, true, false, true, false, false, true, false]),
   (1, [true, true, false, true, false, true, true, false, false, true, false, true, false, false, true]),
   (1, [true, false, true, false, true, false, true, true, true, false, true, false, true, false, false]),
   (1, [true, true, false, true, false, true, false, true, false, true, false, true, false, true, false]),
   (1, [true, true, true, false, true, false, true, false, false, false, true, false, true, false, true]),
   (1, [true, false, true, true, false, true, false, true, true, false, false, true, false, true, false]),
   (1, [true, true, false, true, true, false, true, false, false, true, false, false, true, false, true]),
   (2, [true, true, false, true, false, false, true, false, false, true, false, false, false, false, true]),
   (2, [true, false, true, false, true, false, false, true, true, false, true, false, false, false, false]),
   (2, [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false]),
   (2, [true, false, true, false, true, false, true, false, false, false, true, false, true, false, false]),
   (2, [true, false, false, true, false, true, false, true, false, false, false, true, false, true, false]),
   (2, [true, true, false, false, true, false, true, false, false, false, false, false, true, false, true]),
   (2, [true, false, true, false, false, true, false, true, true, false, false, false, false, true, false])]

private theorem deck_correct : deck = labels.map (fun b=>(pop b, labels.map (fun a=>fit a b))) := by
  decide +kernel

private def mix : List Bool→List Nat→Nat
  | true::ls,x::xs => x+mix ls xs
  | false::ls,_::xs => mix ls xs
  | _,_ => 0

private theorem mix_correct (labels counts : List Nat) (allowed : Nat→Bool) :
    mix (labels.map allowed) counts =
      (((labels.zip counts).filter (fun p=>allowed p.1)).map Prod.snd).sum := by
  induction labels generalizing counts with
  | nil => rfl
  | cons t ts ih =>
    cases counts with
    | nil => cases h : allowed t <;> simp [h,mix]
    | cons n ns => cases h : allowed t <;> simp [h,mix,ih]

def countsCost (counts : List Nat) : Nat := weighted (deck.map Prod.fst) counts

def quickly (counts : List Nat) : List Nat :=
  deck.map (fun (p,compatible)=>p+mix compatible counts)

private theorem cost_count (labels counts : List Nat) :
    weighted (labels.map pop) counts=((labels.zip counts).map (fun p=>pop p.1*p.2)).sum := by
  induction labels generalizing counts with
  | nil => rfl
  | cons t ts ih =>
    cases counts with
    | nil => rfl
    | cons n ns =>
      change pop t*n+weighted (ts.map pop) ns=pop t*n+_
      rw [ih] <;> rfl

theorem countsCost_correct (A : List Nat) : countsCost A=contacts A := by
  unfold countsCost contacts
  rw [deck_correct,List.map_map]
  exact cost_count labels A

theorem quickly_correct (A : List Nat) : quickly A=allWeights A := by
  unfold quickly
  rw [deck_correct,List.map_map]
  simp only [allWeights,Function.comp_def, mix_correct,compatible]

private def selected (row : List Nat) (n m l : Nat) : Bool :=
  if l=0 then one (quickly row) (10-n) (countsCost row) m
  else if l=128 then decide (m∈masks) && checkedMask m row
  else two (quickly row) (10-n) (countsCost row) m l

def verify (n : Nat) : List (List Nat)→List (Nat×Nat)→Bool
  | [], witness => witness.isEmpty
  | A::as, witness =>
    let weights := quickly A
    let cost := countsCost A
    if cost+maximum weights*(10-n)<39 then verify n as witness else
      match witness with
      | [] => false
      | (m,l)::next =>
        selected A n m l && verify n as next

theorem verify_sound (n : Nat) (rows : List (List Nat)) (witness : List (Nat×Nat))
    (passed : verify n rows witness=true)
    (A B : List Nat) (member : A∈rows) (hA : A.length=15) (hB : B.length=15)
    (amount : B.sum=10-n) (raw : 39≤contacts A+weighted (allWeights A) B) : matchOnShore A=true ∨ matchOnShore B=true := by
  induction rows generalizing witness with
  | nil => simp at member
  | cons row tail ih =>
    change (if countsCost row+maximum (quickly row)*(10-n)<39 then verify n tail witness else _) = true at passed
    rw [countsCost_correct,quickly_correct] at passed
    by_cases cheap : contacts row+maximum (allWeights row)*(10-n)<39
    · rw [if_pos cheap] at passed
      rcases List.mem_cons.mp member with equal | rest
      · subst row
        have cap := weighted_bound (allWeights A) B
        rw [amount] at cap
        omega
      exact ih witness passed rest
    rw [if_neg cheap] at passed
    cases witness with
    | nil => contradiction
    | cons pair remainder =>
      obtain ⟨m,l⟩ := pair
      change (selected row n m l && verify n tail remainder)=true at passed
      obtain ⟨chosen,suffix⟩ := Bool.and_eq_true_iff.mp passed
      rcases List.mem_cons.mp member with equal | rest
      · subst row
        unfold selected at chosen
        rw [quickly_correct,countsCost_correct] at chosen
        by_cases lone : l=0
        · rw [if_pos lone] at chosen
          exact .inr (one_sound A B hA hB (10-n) m amount chosen raw)
        rw [if_neg lone] at chosen
        by_cases onLeft : l=128
        · rw [if_pos onLeft] at chosen
          obtain ⟨which,matching⟩ := Bool.and_eq_true_iff.mp chosen
          exact .inl (List.any_eq_true.mpr ⟨m,of_decide_eq_true which,matching⟩)
        rw [if_neg onLeft] at chosen
        exact .inr (two_sound A B hA hB (10-n) m l amount chosen raw)
      exact ih remainder suffix rest

#print axioms verify_sound

end Erdos556External.C5SevenRimMaskTables
