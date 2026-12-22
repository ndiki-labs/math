module
public meta import Lean.PrivateName
import all Odd29FiveContactBlock
import all Odd29FiveDetourStock
import all Odd31FiveRecruitTight

namespace Erdos556External.Odd29FiveRecruitTight
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open scoped Classical BigOperators
set_option autoImplicit false
universe u v

private def rows : Fin 8 → Fin 6 := fun i => ([0,1,2,2,3,3,4,5] : List (Fin 6))[i.val]?.getD 0

private structure InsertRule where
  enter : Fin 6
  leave : Fin 6
  path : List (Option (Fin 6))
private def masks : List (Finset (Fin 11)) := [
  {1,2,3,7,9,10},
  {2,3,5,6,7,8,9},
  {1,2,3,5,6,7,8,9},
  {2,3,4,5,6,7,8,9},
  {2,3,5,6,7,8,9,10}]

private def routeSets : List (List InsertRule) := [
  [⟨3,5,[some 0,some 1,some 2,some 4,some 3,none,some 5]⟩,⟨2,4,[some 0,some 1,some 3,some 2,none,some 4,some 5]⟩,⟨2,5,[some 0,some 1,some 3,some 4,some 2,none,some 5]⟩,⟨1,3,[some 0,some 1,none,some 3,some 2,some 4,some 5]⟩,⟨0,2,[some 0,none,some 2,some 1,some 3,some 4,some 5]⟩,⟨0,3,[some 0,none,some 3,some 1,some 2,some 4,some 5]⟩],
  [⟨2,4,[some 0,some 1,some 2,none,some 4,some 3,some 5]⟩,⟨1,3,[some 0,some 2,some 1,none,some 3,some 4,some 5]⟩,⟨1,4,[some 0,some 2,some 1,none,some 4,some 3,some 5]⟩],
  [⟨2,4,[some 0,some 1,some 2,none,some 4,some 3,some 5]⟩],
  [⟨2,4,[some 0,some 1,some 2,none,some 4,some 3,some 5]⟩,⟨1,3,[some 0,some 2,some 1,none,some 3,some 4,some 5]⟩,⟨1,4,[some 0,some 2,some 1,none,some 4,some 3,some 5]⟩],
  [⟨1,3,[some 0,some 2,some 1,none,some 3,some 4,some 5]⟩]]

private def chargeSets : List (List (Fin 6×Fin 6)) := [
  [],
  [(0,2),(0,3),(2,5),(3,5)],
  [(0,2),(0,3),(1,3),(2,5),(3,5)],
  [(0,2),(0,3),(2,5),(3,5)],
  [(0,2),(0,3),(2,4),(2,5),(3,5)]]

private def mask (k : Fin 5) : Finset (Fin 11) := masks[k.val]?.getD ∅
private def routes (k : Fin 5) : List InsertRule := routeSets[k.val]?.getD []
private def charges (k : Fin 5) : List (Fin 6×Fin 6) := chargeSets[k.val]?.getD []
private def atCharge (k : Fin 5) (i : Fin (charges k).length) : Fin 6×Fin 6 := (charges k)[i.val]

private def withExtra (k : Fin 5) (R : InsertRule) : Option (Fin 6)→Option (Fin 6)→Prop
  | some a,some b => Odd34FiveGraph.graph (mask k) a b
  | none,some a | some a,none => a=R.enter ∨ a=R.leave
  | none,none => False

private instance (k : Fin 5) (R : InsertRule) (a b : Option (Fin 6)) : Decidable (withExtra k R a b) := by
  cases a <;> cases b <;> unfold withExtra <;> infer_instance

private theorem certified (k : Fin 5) : ((routes k).all fun R=>
    decide (Detour (q:=5) (some (0:Fin 6)) (some 5) R.path (withExtra k R)))=true := by
  fin_cases k <;> decide +kernel

private theorem masks_cover (M : Finset (Fin 11)) (listed : Odd29FiveDetourStock.Tight M) :
    ∃ k : Fin 5,M=mask k := by
  rcases listed with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  exact ⟨4,rfl⟩

private theorem charged_order (k : Fin 5) :
    ∀ i : Fin (charges k).length,(atCharge k i).1<(atCharge k i).2 ∧
      (atCharge k i).2.val≤(atCharge k i).1.val+3 := by fin_cases k <;> decide +kernel

private theorem core_cap (k : Fin 5) :
    (∑ i : Fin 8,Odd34FiveGraph.modelDegree (mask k) (rows i))+(charges k).length≤
      if k=1 then 26 else 24 := by fin_cases k <;> decide +kernel

private theorem hard_edges : ∀ a b,Odd29FiveContactBlock.edge a b→Odd34FiveGraph.graph (mask 1) a b := by decide +kernel

private theorem column_check (k : Fin 5) : ∀ hit : Fin 6→Bool,
    (∀ i j : Fin 6,i.val+1=j.val → ¬(hit i=true ∧ hit j=true)) →
    ((routes k).all fun R=> !(hit R.enter && hit R.leave))=true →
    Fintype.card {i : Fin 8 // hit (rows i)=true}≤
      2+Fintype.card {j : Fin (charges k).length // hit (atCharge k j).1=true ∧ hit (atCharge k j).2=true} := by
  fin_cases k <;> decide +kernel

macro "odd31Tight%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31FiveRecruitTight name.getId))

theorem shared_centers {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (long : 2≤p)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) :
    contacts P (Q.vertex 2)+contacts P (Q.vertex 3)≤p+1 :=
  (odd31Tight% Erdos556External.Odd31FiveRecruitTight.shared_centers) G P Q long apart standard

private theorem transpose_count {A : Type u} {Z : Type v} [Fintype A] [Fintype Z] (test : A→Z→Prop)
    [∀ a z,Decidable (test a z)] :
    (∑ a : A,Fintype.card {z : Z // test a z})=∑ z : Z,Fintype.card {a : A // test a z} :=
  (odd31Tight% Erdos556External.Odd31FiveRecruitTight.transpose_count) test

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ) (long : 10≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (tight : Odd29FiveDetourStock.Tight (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ i j : Fin 6,i<j → j.val ≤ i.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  let Z := Exterior P Q apart
  obtain ⟨k,profile⟩ := masks_cover _ tight
  have coreBudget : (∑ i : Fin 8,contacts Q (Q.vertex (rows i)))+(charges k).length≤
      if k=1 then 26 else 24 := by
    have agreement : (∑ i : Fin 8,contacts Q (Q.vertex (rows i)))=
        ∑ i : Fin 8,Odd34FiveGraph.modelDegree (Odd36FiveDetourMissing.missing G Q) (rows i) :=
      Finset.sum_congr rfl (fun _ _=>(Odd34FiveGraph.degree_agrees G Q _).symm)
    rw [agreement,profile]
    exact core_cap k
  have known (a b : Fin 6) (e : Odd34FiveGraph.graph (mask k) a b) :
      G.Adj (Q.vertex a) (Q.vertex b) := by
    apply (Odd34FiveGraph.graph_agrees G Q a b).mp
    rwa [profile]
  let hit (a : Fin 6) (z : Z) : Prop := G.Adj (Q.vertex a) z.val.val
  have outsideSep (R : InsertRule) (listed : R∈routes k) (z : Z)
      (hi : hit R.enter z) (hj : hit R.leave z) : False := by
    let name (x : Option (Fin 6)) : V := x.elim z.val.val Q.vertex
    have once : Function.Injective name := by
      intro a b same
      cases a <;> cases b
      · rfl
      · exact (z.property _ (Subtype.ext same.symm)).elim
      · exact (z.property _ (Subtype.ext same)).elim
      exact congrArg some (Q.injective same)
    have offP (i : Fin (p+1)) (a : Option (Fin 6)) : P.vertex i≠name a := by
      cases a
      · exact z.val.property i
      exact apart i _
    apply detour
    have solution := of_decide_eq_true (List.all_eq_true.mp (certified k) R listed)
    refine Odd35LocalRoute.extend G P Q name once offP (some 0) (some 5) rfl rfl
      R.path (withExtra k R) solution ?_
    intro a b e
    cases a <;> cases b
    · exact e.elim
    · rcases e with rfl|rfl
      · exact hi.symm
      exact hj.symm
    · rcases e with rfl|rfl
      · exact hi
      exact hj
    exact known _ _ e
  have consecutive (i j : Fin 6) (step : i.val+1=j.val) (z : Z)
      (hi : hit i z) (hj : hit j z) : False :=
    ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) (liftOutside P Q apart)
        z.val z.property i j step hi.symm hj.symm)
  let line (i : Fin 8) (z : Z) := hit (rows i) z
  let pay (i : Fin (charges k).length) (z : Z) := hit (atCharge k i).1 z ∧ hit (atCharge k i).2 z
  have bound (z : Z) : Fintype.card {i : Fin 8 // line i z}≤
      2+Fintype.card {i : Fin (charges k).length // pay i z} := by
    let B (a : Fin 6) : Bool := decide (hit a z)
    have skips (i j : Fin 6) (step : i.val+1=j.val) : ¬(B i=true ∧ B j=true) := by
      rintro ⟨left,right⟩
      exact consecutive i j step z (of_decide_eq_true left) (of_decide_eq_true right)
    have impossible : ((routes k).all fun R=> !(B R.enter && B R.leave))=true := by
      apply List.all_eq_true.mpr
      intro R listed
      rw [Bool.not_eq_true']
      apply Bool.eq_false_of_not_eq_true
      intro both
      obtain ⟨hi,hj⟩ := Bool.and_eq_true_iff.mp both
      exact outsideSep R listed z (of_decide_eq_true hi) (of_decide_eq_true hj)
    have price := column_check k B skips impossible
    have eqL : Fintype.card {i : Fin 8 // B (rows i)=true}=Fintype.card {i : Fin 8 // line i z} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun i=>by simp [B,line])
    have eqP : Fintype.card {i : Fin (charges k).length // B (atCharge k i).1=true ∧ B (atCharge k i).2=true}=
        Fintype.card {i : Fin (charges k).length // pay i z} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun i=>by simp [B,pay])
    rwa [eqL,eqP] at price
  have spare (i : Fin (charges k).length) : Fintype.card {z : Z // pay i z}≤1 := by
    have unique : Subsingleton {z : Z // pay i z} := ⟨fun x y=>Subtype.ext
      (noRepeat _ _ (charged_order k i).1 (charged_order k i).2 _ _ x.property.1 x.property.2
        y.property.1 y.property.2)⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr unique
  have totalOutside : (∑ i : Fin 8,Fintype.card {z : Z // line i z})≤2*Fintype.card Z+(charges k).length := by
    rw [transpose_count line]
    have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset Z)) (fun z _=>bound z)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at sum
    rw [←transpose_count pay] at sum
    have paySum := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin (charges k).length))) (fun i _=>spare i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_one] at paySum
    omega
  have sumIdentity (f : Fin 6→Nat) : (∑ i : Fin 8,f (rows i))=(∑ i : Fin 6,f i)+f 2+f 3 := by
    have eight : (Finset.univ : Finset (Fin 8))={0,1,2,3,4,5,6,7} := by decide +kernel
    have six : (Finset.univ : Finset (Fin 6))={0,1,2,3,4,5} := by decide +kernel
    rw [eight,six]
    simp [rows,Finset.sum_insert,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have pBudget : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p+7 := by
    calc
      _ = (∑ i : Fin 6,contacts P (Q.vertex i))+
          (contacts P (Q.vertex 2)+contacts P (Q.vertex 3)) := by
        rw [←Nat.add_assoc]
        exact sumIdentity (fun i=>contacts P (Q.vertex i))
      _ ≤ (p+5+1)+(p+1) := Nat.add_le_add (contacts_total G P Q apart standard)
        (shared_centers G P Q (by omega) apart standard)
      _ = 2*p+7 := by omega
  have one (i : Fin 8) : δ≤contacts P (Q.vertex (rows i))+contacts Q (Q.vertex (rows i))+
      Fintype.card {z : Z // line i z} := by
    let x : Outside P := ⟨Q.vertex (rows i),fun j=>apart j _⟩
    have low := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at low
    exact low
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 8))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  have size := split_order G P Q apart
  change Fintype.card V=p+7+Fintype.card Z at size
  by_cases hard : k=1
  · rw [if_pos hard] at coreBudget
    have sharper : (∑ i : Fin 8,contacts P (Q.vertex (rows i)))≤2*p+5 := by
      rw [sumIdentity (fun i=>contacts P (Q.vertex i))]
      apply Odd29FiveContactBlock.contacts_bound G P Q long apart standard
      intro a b e
      apply known
      rw [hard]
      exact hard_edges a b e
    omega
  rw [if_neg hard] at coreBudget
  omega

#print axioms exclude
end Erdos556External.Odd29FiveRecruitTight
