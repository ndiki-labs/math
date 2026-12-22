module
public meta import Lean.PrivateName
import all Odd37DoubleFourRoutes
import all Odd39SixDetour

/-! Private Erdős #556 collaboration under Christian Hissibini.
Exclude two four-contact witnesses at surplus thirteen. -/
namespace Erdos556External.C46StockDoubleFour

open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd39FanPathLift Odd37DoubleFourOrders
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd35DoubleBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))
macro "odd35PriorSix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39SixDetour name.getId))

private def code (m : Fin 3) : Fin 7 → Fin 9 :=
  fun i=>(if m=0 then ([1,0,7,2,3,4,8] : List (Fin 9))
    else if m=1 then [5,6,7,4,3,2,8] else [1,0,7,2,3,4,5])[i.val]?.getD 0

private def select (m : Fin 3) : Fin 4 → Fin 7 :=
  fun i=>(if m=2 then ([0,4,6,2] : List (Fin 7)) else [0,4,2,6])[i.val]?.getD 0

private theorem code_inj (m : Fin 3) : Function.Injective (code m) := by fin_cases m <;> decide
private theorem select_inj (m : Fin 3) : Function.Injective (select m) := by fin_cases m <;> decide

private def pair {α : Type u} (b c : α) (i : Fin 2) : α := if i=0 then b else c

private theorem cardExtra {Z : Type u} [Fintype Z] {k : Nat}
    (b c : Z) (different : b≠c) (row : Fin k→Z→Prop) [∀ i z,Decidable (row i z)]
    (noPair : ∀ i j : Fin k,i ≠ j → ∀ z,¬(row i z ∧ row j z))
    (missB : ∀ i,¬row i b) (missC : ∀ i,¬row i c) :
    (∑ i : Fin k,Fintype.card {z // row i z})+2≤Fintype.card Z := by
  classical
  let D := Σ i : Fin k,{z : Z // row i z}
  let embed : D ⊕ Fin 2 → Z := Sum.elim (fun x=>x.2.val) (pair b c)
  have chooseInj : Function.Injective (pair b c) := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [pair,Ne.symm different]
  have unused (i : Fin k) (t : Fin 2) : ¬row i (pair b c t) := by
    fin_cases t <;> first | exact missB i | exact missC i
  have inj : Function.Injective embed := by
    rintro (⟨i,x⟩|u) (⟨j,y⟩|v) eq
    · change x.val=y.val at eq
      by_cases same : i=j
      · subst j
        have equal : x=y := Subtype.ext eq
        subst y
        rfl
      exact (noPair i j same x.val ⟨x.property,eq.symm ▸ y.property⟩).elim
    · exact (unused i v ((show x.val=pair b c v from eq) ▸ x.property)).elim
    · exact (unused j u ((show y.val=pair b c u from eq.symm) ▸ y.property)).elim
    exact congrArg Sum.inr (chooseInj eq)
  simpa [D,Fintype.card_sum,Fintype.card_sigma] using Fintype.card_le_of_injective embed inj

private theorem exclude_mode {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 38≤δ) (roof : p≤43) (margin : Fintype.card V+13≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (bc : b ≠ c)
    (evenB : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) b.val.val)
    (evenC : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) c.val.val)
    (oddB : ∀ i : Fin 7,i.val%2=1 → ¬G.Adj (Q.vertex i) b.val.val)
    (oddC : ∀ i : Fin 7,i.val%2=1 → ¬G.Adj (Q.vertex i) c.val.val)
    (v1 : contacts Q (Q.vertex 1)≤4) (v3 : contacts Q (Q.vertex 3)≤4)
    (v5 : contacts Q (Q.vertex 5)≤4)
    (cB : contacts Q b.val.val≤4) (cC : contacts Q c.val.val≤4)
    (m : Fin 3)
    (tight : m=0 → contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)≤7)
    (tightRev : m=1 → contacts Q (Q.vertex 5)+contacts Q (Q.vertex 3)≤7)
    (full : m=2 → ∀ i j : Fin 7,i.val%2=1 → j.val%2=0 → G.Adj (Q.vertex i) (Q.vertex j)) :
    False := by
  classical
  let E := pair b c
  have inj : Function.Injective E := by
    intro i j e
    have cases (k : Fin 2) : k=0 ∨ k=1 := by omega
    rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;>
      simp_all [E,pair,bc,bc.symm]
  have bcApart : ¬G.Adj b.val.val c.val.val := by
    intro edge
    apply detour
    let f (t : Fin 8) : Fin 9 := ([0,1,2,3,4,7,8,6] : List (Fin 9))[t.val]?.getD 0
    apply lift E inj (d := 1) f (by decide +kernel) (by decide) (by decide) rfl rfl
    intro t
    fin_cases t
    · exact Q.step 0
    · exact Q.step 1
    · exact Q.step 2
    · exact Q.step 3
    · exact evenB 4 (by decide)
    · exact edge
    exact (evenC 6 (by decide)).symm
  have edges (i : Fin 6) : G.Adj (label E (code m i.castSucc)) (label E (code m i.succ)) := by
    fin_cases m <;> fin_cases i <;>
      first | exact (Q.step 0).symm | exact (Q.step 5).symm | exact Q.step 5 | exact (Q.step 4).symm |
        exact (Q.step 3).symm | exact (Q.step 2).symm | exact Q.step 2 | exact Q.step 3 |
        exact Q.step 4 | exact evenB 0 (by decide) | exact evenB 6 (by decide) |
        exact (evenB 2 (by decide)).symm | exact (evenB 4 (by decide)).symm |
        exact evenC 2 (by decide) | exact evenC 4 (by decide)
  have avoids (x : Fin (p+1)) (j : Fin 9) : P.vertex x ≠ label E j := by
    refine Fin.addCases (m:=7) (n:=2) ?_ ?_ j
    · intro i
      change P.vertex x ≠ Fin.append Q.vertex (fun t=>(E t).val.val) (Fin.castAdd 2 i)
      rw [Fin.append_left]
      exact apart x i
    intro i
    rw [extra_label]
    exact (E i).val.property x
  let carrier : Path G.Adj 7 := ⟨label E∘code m,(label_inj E inj).comp (code_inj m),edges⟩
  let B (i : Fin 4) : Outside P := ⟨carrier.vertex (select m i),fun k=>avoids k (code m (select m i))⟩
  have budgetP : fourSum (fun i=>contacts P (B i).val)≤p+7 := by
    exact (odd35DoubleBudget% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P carrier
      (fun k j=>avoids k (code m j)) standard (fun i=>(B i).val) (select m) (select_inj m) (fun _=>rfl)
  let Z := Exterior P Q apart
  let test (i : Fin 4) (z : Z) := G.Adj (B i).val z.val.val
  have entries (w : Z) (i : Fin 4) :
      (B i).val=label (Odd37DoubleFourRoutes.extra b c w) (row m i) := by
    fin_cases m <;> fin_cases i <;> rfl
  have hasB (i : Fin 4) (edge : test i b) : m ≠ 2 ∧ i=3 := by
    fin_cases m <;> fin_cases i <;>
      first | exact (oddB 1 (by decide) edge).elim | exact (oddB 3 (by decide) edge).elim |
        exact (oddB 5 (by decide) edge).elim | exact (G.irrefl edge).elim | decide
  have hasC (i : Fin 4) (edge : test i c) : i=(if m=2 then 3 else 2) := by
    fin_cases m <;> fin_cases i <;>
      first | exact (oddC 1 (by decide) edge).elim | exact (oddC 3 (by decide) edge).elim |
        exact (oddC 5 (by decide) edge).elim | exact (G.irrefl edge).elim | decide
  have noPairOrder (i j : Fin 4) (ordered : i.val < j.val) (w : Z)
      (l : test i w) (r : test j w) : False := by
    have bw : b ≠ w := by
      intro eq
      subst w
      have same := congrArg (fun x : Fin 4=>x.val) ((hasB i l).2.trans (hasB j r).2.symm)
      omega
    have cw : c ≠ w := by
      intro eq
      subst w
      have same := congrArg (fun x : Fin 4=>x.val) ((hasC i l).trans (hasC j r).symm)
      omega
    change G.Adj (B i).val w.val.val at l
    change G.Adj (B j).val w.val.val at r
    rw [entries] at l r
    exact detour (Odd37DoubleFourRoutes.extend G P Q apart m b c w bc bw cw evenB evenC full i j ordered l r)
  have noPair (i j : Fin 4) (ne : i ≠ j) (z : Z) : ¬(test i z ∧ test j z) := by
    rintro ⟨l,r⟩
    rcases lt_or_gt_of_ne ne with before|after
    · exact noPairOrder i j before z l r
    exact noPairOrder j i after z r l
  have inside := four_split G minimum P Q apart B
  simp only [fourSum] at inside
  rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
    exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at inside
  let bill := Fintype.card {z // test 0 z}+Fintype.card {z // test 1 z}+
    Fintype.card {z // test 2 z}+Fintype.card {z // test 3 z}
  change 4*δ≤fourSum (fun i=>contacts P (B i).val)+fourSum (fun i=>contacts Q (B i).val)+bill at inside
  have separated := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at separated
  have missB (i : Fin 4) : ¬test i b := by
    fin_cases m <;> fin_cases i <;>
      first | exact oddB 1 (by decide) | exact oddB 3 (by decide) |
        exact oddB 5 (by decide) | exact fun e=>G.irrefl e | exact fun e=>bcApart e.symm
  have missC (i : Fin 4) : ¬test i c := by
    fin_cases m <;> fin_cases i <;>
      first | exact oddC 1 (by decide) | exact oddC 3 (by decide) |
        exact oddC 5 (by decide) | exact fun e=>G.irrefl e | exact bcApart
  have spare : bill+2≤Fintype.card Z := by
    have indices : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    simpa [bill,indices,Nat.add_assoc] using cardExtra b c bc test noPair missB missC
  have options : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases options with rfl|rfl|rfl
  · have qb : fourSum (fun i=>contacts Q (B i).val)≤15 := by
      change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)+contacts Q b.val.val+contacts Q c.val.val≤15
      have := tight rfl
      omega
    omega
  · have qb : fourSum (fun i=>contacts Q (B i).val)≤15 := by
      change contacts Q (Q.vertex 5)+contacts Q (Q.vertex 3)+contacts Q b.val.val+contacts Q c.val.val≤15
      have := tightRev rfl
      omega
    omega
  have qb : fourSum (fun i=>contacts Q (B i).val)≤16 := by
    change contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)+contacts Q (Q.vertex 5)+contacts Q b.val.val≤16
    omega
  let rows (i : Fin 5) : Z→Prop :=
    if h : i.val<4 then test ⟨i.val,h⟩ else fun w=>G.Adj c.val.val w.val.val
  have mixed (i : Fin 4) (w : Z) (first : test i w)
      (last : G.Adj c.val.val w.val.val) : False := by
    have bw : b≠w := fun eq=>missB i (eq.symm ▸ first)
    have cw : c≠w := fun eq=>G.irrefl (eq.symm ▸ last)
    fin_cases i
    · exact detour (Odd37DoubleFourRoutes.extend G P Q apart 2 c b w bc.symm cw bw evenC evenB full 0 3 (by decide) first last)
    · exact detour (Odd37DoubleFourRoutes.extend G P Q apart 2 c b w bc.symm cw bw evenC evenB full 1 3 (by decide) first last)
    · exact detour (Odd37DoubleFourRoutes.extend G P Q apart 2 c b w bc.symm cw bw evenC evenB full 2 3 (by decide) first last)
    exact detour (Odd37DoubleFourRoutes.extend G P Q apart 0 b c w bc bw cw evenB evenC
      (fun bad=>(by decide : (0 : Fin 3)≠2) bad |>.elim) 2 3 (by decide) first last)
  have separate (i j : Fin 5) (ne : i≠j) (z : Z) : ¬(rows i z ∧ rows j z) := by
    rintro ⟨left,right⟩
    by_cases ih : i.val<4
    · by_cases jh : j.val<4
      · exact noPair ⟨i.val,ih⟩ ⟨j.val,jh⟩
          (fun eq=>ne (Fin.ext (congrArg (fun x : Fin 4=>x.val) eq))) z
          ⟨by simpa [rows,ih] using left,by simpa [rows,jh] using right⟩
      exact mixed ⟨i.val,ih⟩ z (by simpa [rows,ih] using left) (by simpa [rows,jh] using right)
    by_cases jh : j.val<4
    · exact mixed ⟨j.val,jh⟩ z (by simpa [rows,jh] using right) (by simpa [rows,ih] using left)
    exact ne (Fin.ext (by omega))
  have missesB (i : Fin 5) : ¬rows i b := by
    by_cases ih : i.val<4
    · simpa [rows,ih] using missB ⟨i.val,ih⟩
    simpa [rows,ih] using (fun e=>bcApart e.symm : ¬G.Adj c.val.val b.val.val)
  have missesC (i : Fin 5) : ¬rows i c := by
    by_cases ih : i.val<4
    · simpa [rows,ih] using missC ⟨i.val,ih⟩
    simpa [rows,ih] using (fun e=>G.irrefl e : ¬G.Adj c.val.val c.val.val)
  let cExt := Fintype.card {w : Z // G.Adj c.val.val w.val.val}
  have five : bill+cExt+2≤Fintype.card Z := by
    have indices : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
    have tally := cardExtra b c bc rows separate missesB missesC
    simpa [bill,cExt,indices,rows,Nat.add_assoc] using tally
  have cDegree := minimum c.val.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart c.val,
    ShortWindowDetours.exterior_contacts G P Q apart c.val,Nat.card_eq_fintype_card] at cDegree
  change δ≤contacts P c.val.val+contacts Q c.val.val+cExt at cDegree
  have cSparse := BicycleLengthBound.contacts_sparse G P standard c.val.val c.val.property
  omega

private theorem odd_full {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (missing : ∀ i j : Fin 7,i.val%2=1 → j.val%2=1 → ¬G.Adj (Q.vertex i) (Q.vertex j))
    (stock : ∀ i : Fin 7,i.val%2=1 → 4≤contacts Q (Q.vertex i)) :
    ∀ i j : Fin 7,i.val%2=1 → j.val%2=0 → G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  intro i j odd even
  by_contra no
  let A := (Finset.univ : Finset (Fin 7)).filter (fun k=>G.Adj (Q.vertex i) (Q.vertex k))
  let evens : Finset (Fin 7) := {0,2,4,6}
  have each : A⊆evens.erase j := by
    intro k kin
    have near := (Finset.mem_filter.mp kin).2
    refine Finset.mem_erase.mpr ⟨fun e=>no (e ▸ near),?_⟩
    have parity : k.val%2=0 := by
      by_contra unexpected
      exact missing i k odd (by omega) near
    have choices : k=0 ∨ k=2 ∨ k=4 ∨ k=6 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> decide
  have jIn : j∈evens := by
    have choices : j=0 ∨ j=2 ∨ j=4 ∨ j=6 := by omega
    rcases choices with rfl|rfl|rfl|rfl <;> decide
  have size : A.card=contacts Q (Q.vertex i) := (Fintype.card_subtype _).symm
  have bound := Finset.card_le_card each
  rw [size,Finset.card_erase_of_mem jIn,show evens.card=4 by decide] at bound
  have enough := stock i odd
  omega

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 38≤δ) (roof : p≤43) (margin : Fintype.card V+13≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (b c : Exterior P Q apart) (bc : b ≠ c)
    (evenB : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) b.val.val)
    (evenC : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) c.val.val)
    (cB : contacts Q b.val.val≤4) (cC : contacts Q c.val.val≤4) : False := by
  classical
  have l := (odd35PriorSix% Erdos556External.Odd39SixDetour.left_chords_absent) G P Q apart detour b
    (evenB 0 rfl).symm (evenB 2 rfl).symm (evenB 4 rfl).symm
  have r := (odd35PriorSix% Erdos556External.Odd39SixDetour.right_chords_absent) G P Q apart detour b
    (evenB 2 rfl).symm (evenB 4 rfl).symm (evenB 6 rfl).symm
  have v1 := (odd35PriorSix% Erdos556External.Odd39SixDetour.three_missing) G Q 1 3 5
    (by decide) (by decide) (by decide) l.1 l.2
  have v3 := (odd35PriorSix% Erdos556External.Odd39SixDetour.three_missing) G Q 3 1 5
    (by decide) (by decide) (by decide) (fun e=>l.1 e.symm) (fun e=>r.1 e.symm)
  have v5 := (odd35PriorSix% Erdos556External.Odd39SixDetour.three_missing) G Q 5 3 1
    (by decide) (by decide) (by decide) r.1 r.2
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have oddOff (w : Exterior P Q apart)
      (even : ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) w.val.val) :
      ∀ i : Fin 7,i.val%2=1 → ¬G.Adj (Q.vertex i) w.val.val := by
    intro i odd hit
    let j : Fin 7 := ⟨i.val-1,by have := i.isLt;omega⟩
    have jEven : j.val%2=0 := by change (i.val-1)%2=0;omega
    have step : j.val+1=i.val := by change i.val-1+1=i.val;omega
    exact noLift (CommonNeighborExtension.consecutive (edge:=outsideEdge P)
      (fun _ _ e=>e.symm) (liftOutside P Q apart) w.val w.property j i step (even j jEven).symm hit.symm)
  let mode := exclude_mode G minimum stock roof margin P Q apart standard detour b c bc evenB evenC
    (oddOff b evenB) (oddOff c evenC) v1 v3 v5 cB cC
  by_cases left : contacts Q (Q.vertex 1)+contacts Q (Q.vertex 3)≤7
  · exact mode 0 (fun _=>left)
      (fun h=>(by decide : (0 : Fin 3) ≠ 1) h |>.elim)
      (fun h=>(by decide : (0 : Fin 3) ≠ 2) h |>.elim)
  by_cases right : contacts Q (Q.vertex 5)+contacts Q (Q.vertex 3)≤7
  · exact mode 1 (fun h=>(by decide : (1 : Fin 3) ≠ 0) h |>.elim) (fun _=>right)
      (fun h=>(by decide : (1 : Fin 3) ≠ 2) h |>.elim)
  have stock (i : Fin 7) (odd : i.val%2=1) : 4≤contacts Q (Q.vertex i) := by
    have sites : i=1 ∨ i=3 ∨ i=5 := by omega
    rcases sites with rfl|rfl|rfl <;> omega
  have absent (i j : Fin 7) (oddI : i.val%2=1) (oddJ : j.val%2=1) :
      ¬G.Adj (Q.vertex i) (Q.vertex j) := by
    have sites (k : Fin 7) (odd : k.val%2=1) : k=1 ∨ k=3 ∨ k=5 := by omega
    rcases sites i oddI with rfl|rfl|rfl <;> rcases sites j oddJ with rfl|rfl|rfl <;>
      first | exact fun e=>G.irrefl e | exact l.1 | exact l.2 | exact r.1 | exact r.2 |
        exact fun e=>l.1 e.symm | exact fun e=>r.1 e.symm
  exact mode 2 (fun h=>(by decide : (2 : Fin 3) ≠ 0) h |>.elim)
    (fun h=>(by decide : (2 : Fin 3) ≠ 1) h |>.elim) (fun _=>odd_full G Q absent stock)

#print axioms exclude
end Erdos556External.C46StockDoubleFour
