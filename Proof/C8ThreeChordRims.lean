module
public meta import Lean.PrivateName
import all C8OrderTwentyFour

/-! Christian Hissibini, private. Fix one chord of a Hamiltonian cycle.
The remaining chord pairs may conflict using the fixed chord. -/
namespace Erdos556External.C8ThreeChordRims
open RamseyC9 ExteriorBlockReduction C8RimCover
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def distance {m : Nat} (e : Edge m) : Nat :=
  let diff := e.2.val-e.1.val
  min diff (m-diff)

def Allowed {m : Nat} (G : Graph m) (lengths : List Nat) : Prop :=
  ∀ (i : Fin m) (d : Nat),d≤m/2 → G.Adj i (cycleStep i d) → d=1 ∨ d∈lengths

def legalChords (m : Nat) (lengths : List Nat) : List (Edge m) :=
  (chords m).filter (fun e=>lengths.contains (distance e))

private theorem sorted {m : Nat} {e : Edge m} (mem : e∈edgePairs m) : e.1.val<e.2.val := by
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp mem
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  exact of_decide_eq_true (List.mem_filter.mp hw).2

private theorem chordAllowed {m : Nat} (G : Graph m) (lengths : List Nat)
    (legal : Allowed G lengths) {e : Edge m} (mem : e∈chords m)
    (adj : G.Adj e.1 e.2) : distance e∈lengths := by
  have split := List.mem_filter.mp mem
  have ordered := sorted split.1
  have noRim : rim e=false := by
    cases h : rim e
    · rfl
    simp [h] at split
  let gap := e.2.val-e.1.val
  have fit : gap<m := by have hi:=e.2.isLt;omega
  by_cases short : gap≤m/2
  · have len : distance e=gap := by
      change min gap (m-gap)=gap
      exact min_eq_left (by omega)
    have step : cycleStep e.1 gap=e.2 := by
      apply Fin.ext
      change (e.1.val+gap)%m=e.2.val
      rw [show e.1.val+gap=e.2.val by omega,Nat.mod_eq_of_lt e.2.isLt]
    rw [len]
    rcases legal e.1 gap short (step.symm ▸ adj) with one|ok
    · rw [one] at step
      have rimOn : rim e=true := decide_eq_true (Or.inl step)
      rw [noRim] at rimOn
      contradiction
    exact ok
  have step : cycleStep e.2 (m-gap)=e.1 := by
    apply Fin.ext
    change (e.2.val+(m-gap))%m=e.1.val
    rw [show e.2.val+(m-gap)=e.1.val+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt e.1.isLt]
  have len : distance e=m-gap := by
    change min gap (m-gap)=m-gap
    exact min_eq_right (by omega)
  rw [len]
  rcases legal e.2 (m-gap) (by omega) (step.symm ▸ G.symmetric adj) with one|ok
  · rw [one] at step
    have rimOn : rim e=true := decide_eq_true (Or.inr step)
    rw [noRim] at rimOn
    contradiction
  exact ok

macro "threeRimFact%" h:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8RimCover h.getId))

def valid {m : Nat} (fixed a b : Edge m) (vis : Fin 8 → Fin m) : Prop :=
  Function.Injective vis ∧ ∀ i,let e := C8RimCover.ordered (vis i) (vis (Erdos556.next i))
    rim e=true ∨ e=fixed ∨ e=a ∨ e=b

instance {m : Nat} (fixed a b : Edge m) (vis : Fin 8 → Fin m) :
    Decidable (valid fixed a b vis) := by
  unfold valid Function.Injective
  infer_instance

private theorem impossible {m : Nat} (G : Graph m) (cycle : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) {fixed a b : Edge m} {vis : Fin 8 → Fin m}
    (checked : valid fixed a b vis) (present : G.Adj fixed.1 fixed.2)
    (aa : G.Adj a.1 a.2) (bb : G.Adj b.1 b.2) : False := by
  apply avoid
  refine ⟨vis,checked.1,?_⟩
  intro i
  let x := vis i
  let y := vis (Erdos556.next i)
  have hit : G.Adj (C8RimCover.ordered x y).1 (C8RimCover.ordered x y).2 := by
    rcases checked.2 i with near|f|a'|b'
    · exact (threeRimFact% Erdos556External.C8RimCover.rimEdge) G cycle near
    · rw [f];exact present
    · rw [a'];exact aa
    rw [b'];exact bb
  by_cases forward : x<y
  · simpa [C8RimCover.ordered,forward] using hit
  exact G.symmetric (by simpa [C8RimCover.ordered,forward] using hit)

abbrev Prevented (m : Nat) := Edge m × (Fin 8 → Fin m)

structure Plan (m : Nat) where
  forbidden : List (Prevented m)
  rows : List (Row m)

def rowPair {m : Nat} (fixed : Edge m) (certs : List (Witness m)) (a b : Edge m) : Bool :=
  certs.any (fun (x,y,w)=>if x==a && y==b then decide (valid fixed x y w) else false)

private def key {m : Nat} (e : Edge m) : Nat := m*e.1.val+e.2.val

private theorem key_inj {m : Nat} : Function.Injective (key (m:=m)) := by
  intro a b eq
  have rem (e : Edge m) : key e%m=e.2.val := by
    unfold key
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt e.2.isLt]
  have endEq : a.2.val=b.2.val := by
    simpa only [rem] using congrArg (fun n=>n%m) eq
  have prodEq : m*a.1.val=m*b.1.val := by
    unfold key at eq
    rw [endEq] at eq
    exact Nat.add_right_cancel eq
  have firstEq := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt a.1.isLt) prodEq
  exact Prod.ext (Fin.ext firstEq) (Fin.ext endEq)

private def stamp {m : Nat} : List (Edge m) → Nat
  | [] => 0
  | x::xs => (2^key x) ||| stamp xs

private theorem bit_present {m : Nat} (es : List (Edge m)) (e : Edge m) :
    (stamp es).testBit (key e)=true ↔ e∈es := by
  induction es with
  | nil => simp [stamp]
  | cons x rest ih =>
    simp only [stamp,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      List.mem_cons]
    constructor
    · rintro (eq|paid)
      · exact Or.inl (key_inj eq).symm
      exact Or.inr paid
    · rintro (eq|paid)
      · exact Or.inl (congrArg key eq.symm)
      exact Or.inr paid

private theorem subset_of_stamps {m : Nat} {source target : List (Edge m)}
    (tested : (stamp source &&& stamp target)=stamp source) : source⊆target := by
  intro e here
  have asBit := (bit_present source e).mpr here
  have joined := congrArg (fun n=>n.testBit (key e)) tested
  rw [Nat.testBit_and,asBit] at joined
  exact (bit_present target e).mp (by simpa using joined)

private theorem chordNodup (m : Nat) (lengths : List Nat) : (legalChords m lengths).Nodup := by
  have rows (xs : List (Fin m)) (nd : xs.Nodup) :
      (xs.flatMap (fun u=>((List.finRange m).filter (fun v=>decide (u<v))).map (fun v=>(u,v)))).Nodup := by
    induction xs with
    | nil => simp
    | cons u rest ih =>
      obtain ⟨missing,tail⟩ := List.nodup_cons.mp nd
      apply List.nodup_append.mpr
      refine ⟨List.Nodup.map (fun a b eq=>congrArg Prod.snd eq) ((List.nodup_finRange _).filter _),ih tail,?_⟩
      intro a aMem b bMem eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp aMem
      obtain ⟨v,there,vMem⟩ := List.mem_flatMap.mp bMem
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp vMem
      have same : u=v := congrArg Prod.fst eq
      exact missing (same.symm ▸ there)
  exact ((rows _ (List.nodup_finRange m)).filter _).filter _

def check {m : Nat} (lengths : List Nat) (fixed : Edge m) (plan : Plan m) (bound : Nat) : Prop :=
  (stamp (legalChords m lengths) &&& stamp (fixed::plan.forbidden.map Prod.fst ++ plan.rows.flatMap Prod.fst))
    =stamp (legalChords m lengths) ∧
  (∀ bad∈plan.forbidden,valid fixed bad.1 bad.1 bad.2) ∧
  (∀ row∈plan.rows,row.1.Pairwise (fun a b=>rowPair fixed row.2 a b=true)) ∧
  (edgePairs m).countP rim+1+plan.rows.length≤bound

instance {m : Nat} (lengths : List Nat) (fixed : Edge m) (P : Plan m) (bound : Nat) :
    Decidable (check lengths fixed P bound) := by unfold check;infer_instance

theorem check_of_reflection {m : Nat} {lengths : List Nat} {fixed : Edge m} {P : Plan m} {bound : Nat}
    (covers : (stamp (legalChords m lengths) &&&
      stamp (fixed::P.forbidden.map Prod.fst ++ P.rows.flatMap Prod.fst))=stamp (legalChords m lengths))
    (forbidden : P.forbidden.all (fun bad=>decide (valid fixed bad.1 bad.1 bad.2))=true)
    (rows : P.rows.all (fun row=>decide
      (row.1.Pairwise (fun a b=>rowPair fixed row.2 a b=true)))=true)
    (numeric : (edgePairs m).countP rim+1+P.rows.length≤bound) :
    check lengths fixed P bound :=
  ⟨covers,fun x mem=>of_decide_eq_true (List.all_eq_true.mp forbidden x mem),
    fun x mem=>of_decide_eq_true (List.all_eq_true.mp rows x mem),numeric⟩

private theorem clash {m : Nat} (G : Graph m) (cycle : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) {fixed a b : Edge m}
    (present : G.Adj fixed.1 fixed.2) {certs : List (Witness m)}
    (checked : rowPair fixed certs a b=true) (ap : G.Adj a.1 a.2) :
    ¬G.Adj b.1 b.2 := by
  obtain ⟨u,_,valid⟩ := List.any_eq_true.mp checked
  obtain ⟨x,y,w⟩ := u
  change (if x==a && y==b then decide (C8ThreeChordRims.valid fixed x y w) else false)=true at valid
  by_cases equal : (x==a && y==b)=true
  · rw [if_pos equal] at valid
    simp only [Bool.and_eq_true,beq_iff_eq] at equal
    obtain ⟨rfl,rfl⟩ := equal
    exact impossible G cycle avoid (of_decide_eq_true valid) present ap
  rw [if_neg equal] at valid
  contradiction

private theorem rowCount {m : Nat} (G : Graph m) (cycle : ∀ i,G.Adj i (cycleStep i 1))
    (avoid : ¬ContainsExact G 8) {fixed : Edge m} (present : G.Adj fixed.1 fixed.2)
    (certs : List (Witness m)) (es : List (Edge m))
    (certified : es.Pairwise (fun a b=>rowPair fixed certs a b=true)) :
    es.countP (fun e=>by classical exact decide (G.Adj e.1 e.2))≤1 := by
  classical
  induction es with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨others,tail⟩ := List.pairwise_cons.mp certified
    by_cases pa : G.Adj a.1 a.2
    · have empty : rest.countP (fun e=>decide (G.Adj e.1 e.2))=0 := by
        apply List.countP_eq_zero.mpr
        intro b mem
        simp [clash G cycle avoid present (others b mem) pa]
      simp [pa,empty]
    simpa [pa] using ih tail

private theorem count_chords {m : Nat} (G : Graph m) (long : 8≤m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (avoid : ¬ContainsExact G 8)
    (lengths : List Nat) (known : Allowed G lengths) :
    G.edgeCount=(edgePairs m).countP rim+
      (legalChords m lengths).countP (fun e=>by classical exact decide (G.Adj e.1 e.2)) := by
  classical
  rw [(threeRimFact% Erdos556External.C8RimCover.countPartition) G long cycle avoid]
  congr 1
  rw [legalChords,List.countP_filter]
  apply List.countP_congr
  intro e mem
  by_cases hit : G.Adj e.1 e.2
  · have allowed := chordAllowed G lengths known mem hit
    simp [hit,allowed]
  simp [hit]

theorem edge_cap {m limit : Nat} (G : Graph m) (long : 8≤m)
    (cycle : ∀ i,G.Adj i (cycleStep i 1)) (avoid : ¬ContainsExact G 8)
    (lengths : List Nat) (known : Allowed G lengths) (fixed : Edge m)
    (present : G.Adj fixed.1 fixed.2) (plan : Plan m) (certified : check lengths fixed plan limit) :
    G.edgeCount≤limit := by
  classical
  obtain ⟨coverage,blocked,validRow,numeric⟩ := certified
  let paid (e : Edge m) := decide (G.Adj e.1 e.2)
  have zeros : (plan.forbidden.map Prod.fst).countP paid=0 := by
    apply List.countP_eq_zero.mpr
    intro e mem
    obtain ⟨block,here,rfl⟩ := List.mem_map.mp mem
    have missing : ¬G.Adj block.1.1 block.1.2 :=
      fun hit=>impossible G cycle avoid (blocked block here) present hit hit
    simpa only [paid,decide_eq_true_eq] using missing
  have sum (rows : List (Row m))
      (use : ∀ row∈rows,row.1.Pairwise (fun a b=>rowPair fixed row.2 a b=true)) :
      (rows.flatMap Prod.fst).countP paid≤rows.length := by
    induction rows with
    | nil => simp
    | cons row rest ih =>
      have first := rowCount G cycle avoid present row.2 row.1 (use row (by simp))
      have tail := ih (fun r mem=>use r (List.mem_cons_of_mem _ mem))
      change row.1.countP paid≤1 at first
      simp only [List.flatMap_cons,List.countP_append,List.length_cons]
      omega
  have limitRows := sum plan.rows validRow
  let written := fixed::plan.forbidden.map Prod.fst ++ plan.rows.flatMap Prod.fst
  have included : legalChords m lengths⊆written := subset_of_stamps coverage
  have sourceNodup := (chordNodup m lengths).filter paid
  have byCount := sourceNodup.length_le_of_subset
    (show (legalChords m lengths).filter paid⊆written.filter paid from fun _ mem=>
      List.mem_filter.mpr ⟨included (List.mem_filter.mp mem).1,(List.mem_filter.mp mem).2⟩)
  rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter] at byCount
  change (legalChords m lengths).countP paid≤
    (fixed::plan.forbidden.map Prod.fst ++ plan.rows.flatMap Prod.fst).countP paid at byCount
  simp only [List.countP_cons,List.countP_append,show paid fixed=true from decide_eq_true present,if_true,
    zeros,Nat.zero_add] at byCount
  have total := count_chords G long cycle avoid lengths known
  change G.edgeCount=(edgePairs m).countP rim+(legalChords m lengths).countP paid at total
  omega

#print axioms edge_cap
end Erdos556External.C8ThreeChordRims
