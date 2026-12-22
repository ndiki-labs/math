module
public meta import Lean.PrivateName
import all Odd36CrossCharge
import all OddWindowChord
import all Odd33NearCliqueBudget
import all Odd29ThreeNoFans9
import all Odd29Q3SingleBudget
import all Odd29P10NoFans
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. Three-edge detours at margin nine. -/
namespace Erdos556External.Odd29ThreeDetourSplit9

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

macro "odd70ThreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem full_of_three {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4)
    {i j : Fin 4} (ne : i≠j) (rich : 3≤contacts Q (Q.vertex i)) : G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  by_contra absent
  let S := (Finset.univ : Finset (Fin 4)).filter (fun k=>G.Adj (Q.vertex i) (Q.vertex k))
  have sub : S⊆((Finset.univ.erase i).erase j) := by
    intro k hk
    have link := (Finset.mem_filter.mp hk).2
    exact Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ link),
      Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ link),Finset.mem_univ _⟩⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at bound
  have same : contacts Q (Q.vertex i)=S.card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  omega

private theorem chord_count {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) :
    fourSum (fun r=>contacts Q (Q.vertex r))=6+
      2*((if G.Adj (Q.vertex 0) (Q.vertex 2) then 1 else 0)+
        (if G.Adj (Q.vertex 0) (Q.vertex 3) then 1 else 0)+
        (if G.Adj (Q.vertex 1) (Q.vertex 3) then 1 else 0)) := by
  classical
  have vertices : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  have card (j : Fin 4) : contacts Q (Q.vertex j)=
      (if G.Adj (Q.vertex j) (Q.vertex 0) then 1 else 0)+
      (if G.Adj (Q.vertex j) (Q.vertex 1) then 1 else 0)+
      (if G.Adj (Q.vertex j) (Q.vertex 2) then 1 else 0)+
      (if G.Adj (Q.vertex j) (Q.vertex 3) then 1 else 0) := by
    unfold contacts
    rw [Fintype.card_subtype,Finset.card_filter]
    simp [vertices,Nat.add_assoc]
  have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have back02 : G.Adj (Q.vertex 2) (Q.vertex 0) ↔ G.Adj (Q.vertex 0) (Q.vertex 2) := G.adj_comm _ _
  have back03 : G.Adj (Q.vertex 3) (Q.vertex 0) ↔ G.Adj (Q.vertex 0) (Q.vertex 3) := G.adj_comm _ _
  have back13 : G.Adj (Q.vertex 3) (Q.vertex 1) ↔ G.Adj (Q.vertex 1) (Q.vertex 3) := G.adj_comm _ _
  unfold fourSum
  dsimp only
  rw [card 0,card 1,card 2,card 3]
  simp only [G.irrefl,e01,e01.symm,e12,e12.symm,e23,e23.symm,back02,back03,back13,
    ite_true,ite_false]
  omega

theorem split {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ) (long : 10≤p) (stock : 45≤δ) (roof : p≤56)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (3+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun r (z : Exterior P Q apart)=>G.Adj (Q.vertex r) z.val.val) 2) := by
    classical
    let q := 3
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    let h := 0
    have room : h+3≤q := by decide
    let A := firstRows T h room
    let row (r : Fin 4) (z : Z) := G.Adj (A r).val z.val.val
    let E := T.window (D:=3) ⟨0,by decide⟩
    have pBound : fourSum (fun r=>contacts P (A r).val)≤p+4 := by
      exact (odd70ThreeFact% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) noStandard (fun r=>(A r).val) id (fun _ _ e=>e) (fun _=>rfl)
    have each (r : Fin 4) : contacts Q (A r).val≤3 :=
      contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q ⟨h+r.val,by have := r.isLt;omega⟩
    have qBound : fourSum (fun r=>contacts Q (A r).val)≤12 := by
      have e₀ := each 0
      have e₁ := each 1
      have e₂ := each 2
      have e₃ := each 3
      unfold fourSum
      dsimp only
      omega
    have counted := four_split G minimum P Q apart A
    have order := split_order G P Q apart
    have double : Nonempty (FourRowNonconsecutive.Witnesses row 2) := by
      by_contra absence
      have externalCap : Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}≤Fintype.card Z+2 := by
        by_contra! greater
        exact absence (Odd36CrossCharge.recruit G P Q apart noDetour h room (by
          change Fintype.card Z+2 <
            Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
            Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}
          omega))
      have charge (pLimit qLimit extLimit : Nat)
          (paidP : fourSum (fun r=>contacts P (A r).val)≤p+pLimit)
          (paidQ : fourSum (fun r=>contacts Q (A r).val)≤qLimit)
          (paidZ : Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
            Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}≤Fintype.card Z+extLimit) :
          14≤pLimit+qLimit+extLimit := by
        unfold fourSum at counted paidP paidQ
        dsimp only at counted paidP paidQ
        rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
          exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
        change 4*δ≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
        change Fintype.card V=p+3+2+Fintype.card Z at order
        omega
      have index (i : Fin 4) : (A i).val=Q.vertex i :=
        congrArg Q.vertex (Fin.ext (Nat.zero_add _))
      let a := G.Adj (Q.vertex 0) (Q.vertex 2)
      let b := G.Adj (Q.vertex 0) (Q.vertex 3)
      let c := G.Adj (Q.vertex 1) (Q.vertex 3)
      have parity : fourSum (fun r=>contacts Q (Q.vertex r))=6+
          2*((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)) := chord_count G Q
      have start := charge 4 _ 2 pBound (le_refl _) externalCap
      simp only [index] at start
      have one : a ∨ b ∨ c := by
        by_contra! missing
        simp [missing.1,missing.2.1,missing.2.2] at parity
        omega
      have firstPaid : fourSum (fun r=>contacts P (A r).val)≤p+3 := by
        simp only [index]
        rcases one with left|mid|right
        · exact Odd29Q3SingleBudget.chord02_pay G P Q apart noStandard (by omega) left
        · exact Odd29Q3SingleBudget.chord03_pay G P Q apart noStandard (by omega) mid
        exact Odd29Q3SingleBudget.chord13_pay G P Q apart noStandard (by omega) right
      have second := charge 3 _ 2 firstPaid (le_refl _) externalCap
      simp only [index] at second
      have atLeastTwo : 10≤fourSum (fun r=>contacts Q (Q.vertex r)) := by omega
      have two : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c) := by
        by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
          simp [ha,hb,hc] at parity ⊢ <;> omega
      have shorterBudget : fourSum (fun r=>contacts P (A r).val)≤p+1 := by
        by_cases exactTen : p=10
        · by_contra! heavy
          have physicalHeavy : 12≤fourSum (fun r=>contacts P (Q.vertex r)) := by
            simp only [index] at heavy
            omega
          have window : ∀ start,(Odd29BlockPartition.block G P Q.vertex start 5).card≤4 := by
            rcases two with ⟨ea,eb⟩|⟨ea,ec⟩|⟨eb,ec⟩
            · exact Odd29Q3SingleBudget.chords02_03_window G P Q apart noStandard ea eb
            · exact Odd29Q3SingleBudget.chords02_13_window G P Q apart noStandard ea ec
            exact Odd29Q3SingleBudget.chords03_13_window G P Q apart noStandard eb ec
          obtain ⟨perm,cycle⟩ : ∃ perm : Fin 4 ≃ Fin 4,
              ∀ j,G.Adj (Q.vertex (perm j)) (Q.vertex (perm (j+1))) := by
            by_cases last : b
            · refine ⟨Equiv.refl _,?_⟩
              intro j
              fin_cases j
              · exact Q.step 0
              · exact Q.step 1
              · exact Q.step 2
              exact last.symm
            have both : a ∧ c := by
              rcases two with ⟨ea,eb⟩|both|⟨eb,ec⟩
              · exact (last eb).elim
              · exact both
              exact (last eb).elim
            refine ⟨Equiv.swap 2 3,?_⟩
            intro j
            fin_cases j
            · exact Q.step 0
            · exact both.2
            · exact (Q.step 2).symm
            exact both.1.symm
          have physicalAbsence : ¬Nonempty (FourRowNonconsecutive.Witnesses
              (fun r (z : Exterior P Q apart)=>G.Adj (Q.vertex r) z.val.val) 2) := by
            rintro ⟨w⟩
            exact absence ⟨⟨w.first,w.last,w.gap,w.vertices,w.distinct,
              fun j=>by unfold row;rw [index];exact w.starts j,
              fun j=>by unfold row;rw [index];exact w.ends j⟩⟩
          subst p
          exact Odd29P10NoFans.impossible G minimum stock margin P Q apart noStandard noDetour
            physicalAbsence physicalHeavy window perm cycle
        have eleven : 11≤p := by omega
        simp only [index]
        rcases two with ⟨ea,eb⟩|⟨ea,ec⟩|⟨eb,ec⟩
        · exact Odd29Q3SingleBudget.chords02_03_pay G P Q apart noStandard eleven ea eb
        · exact Odd29Q3SingleBudget.chords02_13_pay G P Q apart noStandard eleven ea ec
        exact Odd29Q3SingleBudget.chords03_13_pay G P Q apart noStandard eleven eb ec
      have full : 12≤fourSum (fun r=>contacts Q (Q.vertex r)) := by
        have lower := charge 1 _ 2 shorterBudget (le_refl _) externalCap
        simp only [index] at lower
        omega
      have richAt (r : Fin 4) : 3≤contacts Q (Q.vertex r) := by
        have cap (i : Fin 4) : contacts Q (Q.vertex i)≤3 := by rw [←index];exact each i
        have c0 := cap 0
        have c1 := cap 1
        have c2 := cap 2
        have c3 := cap 3
        unfold fourSum at full
        dsimp only at full
        have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
        rcases options with rfl|rfl|rfl|rfl <;> omega
      have clique (i j : Fin 4) (ne : i≠j) : G.Adj (Q.vertex i) (Q.vertex j) :=
        full_of_three G Q ne (richAt i)
      have many : Fintype.card Z+1≤Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
        unfold fourSum at counted shorterBudget qBound
        dsimp only at counted shorterBudget qBound
        rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
          exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
        change 4*δ≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
        change Fintype.card V=p+3+2+Fintype.card Z at order
        omega
      let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
      have hit {r : Fin 4} {z : Z} (mem : z∈S r) : row r z := (Finset.mem_filter.mp mem).2
      have nil (r s : Fin 4) (closed : ∀ z,¬(row r z ∧ row s z)) : (S r∩S s).card=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z mem
        obtain ⟨lr,ls⟩ := Finset.mem_inter.mp mem
        exact closed z ⟨hit lr,hit ls⟩
      have c01 := nil 0 1 (consecutive_disjoint G P Q apart noDetour h room 0 1 (by decide))
      have c12 := nil 1 2 (consecutive_disjoint G P Q apart noDetour h room 1 2 (by decide))
      have c23 := nil 2 3 (consecutive_disjoint G P Q apart noDetour h room 2 3 (by decide))
      have c02 : (S 0∩S 2).card=0 := nil 0 2 (fun z ⟨first,last⟩=>noLift
        (OddWindowChord.extend_right symmetric T (i:=0) (j:=2) (by decide) (by decide)
          z.val z.property first last.symm (clique 1 3 (by decide))))
      have c13 : (S 1∩S 3).card=0 := nil 1 3 (fun z ⟨first,last⟩=>noLift
        (OddWindowChord.extend_left symmetric T (i:=1) (j:=3) (by decide) (by decide) (by decide)
          z.val z.property first last.symm (clique 0 2 (by decide))))
      have c03 : (S 0∩S 3).card≤1 := by
        by_contra! larger
        let U := {z : Z // z∈S 0∩S 3}
        have eq : Fintype.card U=(S 0∩S 3).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
        obtain ⟨select⟩ : Nonempty (Fin 2 ↪ U) :=
          Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,eq] using (show 2≤(S 0∩S 3).card by omega))
        exact absence ⟨⟨0,3,by decide,fun i=>(select i).val,fun _ _ eq=>select.injective (Subtype.ext eq),
          fun i=>hit (Finset.mem_inter.mp (select i).property).1,
          fun i=>hit (Finset.mem_inter.mp (select i).property).2⟩⟩
      have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
      have domain : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
      have countAt (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
        (fanFact% Erdos556External.TwoPathExtension.filter_card) _
      rw [countAt 0,countAt 1,countAt 2,countAt 3] at many
      have one : (S 0∩S 3).card=1 := by omega
      obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<(S 0∩S 3).card by omega)
      have fullUnion : (((S 0∪S 1)∪S 2)∪S 3)=Finset.univ :=
        Finset.eq_univ_of_card _ (by omega)
      have physical (r : Fin 4) (z : Z) : row r z ↔ G.Adj (Q.vertex r) z.val.val := by
        change G.Adj (A r).val z.val.val ↔ _
        rw [index]
      have covered (z : Z) : ∃ r,G.Adj z.val.val (Q.vertex r) := by
        have mem : z∈((S 0∪S 1)∪S 2)∪S 3 := fullUnion ▸ Finset.mem_univ z
        simp only [Finset.mem_union] at mem
        rcases mem with ((mem|mem)|mem)|mem
        · exact ⟨0,((physical _ _).1 (hit mem)).symm⟩
        · exact ⟨1,((physical _ _).1 (hit mem)).symm⟩
        · exact ⟨2,((physical _ _).1 (hit mem)).symm⟩
        exact ⟨3,((physical _ _).1 (hit mem)).symm⟩
      have eachSmall (z : Z) (away : z≠w) : contacts Q z.val.val≤1 := by
        let hits := (Finset.univ : Finset (Fin 4)).filter (fun r=>G.Adj z.val.val (Q.vertex r))
        have count : contacts Q z.val.val=hits.card :=
          (fanFact% Erdos556External.TwoPathExtension.filter_card) _
        rw [count]
        apply Finset.card_le_one.mpr
        intro i hi j hj
        have edgeI := (Finset.mem_filter.mp hi).2
        have edgeJ := (Finset.mem_filter.mp hj).2
        have mem (r : Fin 4) (e : G.Adj z.val.val (Q.vertex r)) : z∈S r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(physical _ _).2 e.symm⟩
        have empty {i j : Fin 4} (zero : (S i∩S j).card=0)
            (hi : z∈S i) (hj : z∈S j) : False :=
          Finset.notMem_empty z ((Finset.card_eq_zero.mp zero) ▸ Finset.mem_inter.mpr ⟨hi,hj⟩)
        have exceptional (hi : z∈S 0) (hj : z∈S 3) : False :=
          away (Finset.card_le_one.mp one.le z (Finset.mem_inter.mpr ⟨hi,hj⟩) w hw)
        have list (r : Fin 4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
        rcases list i with rfl|rfl|rfl|rfl <;> rcases list j with rfl|rfl|rfl|rfl
        all_goals first | rfl | exfalso
        all_goals
          first
          | exact empty c01 (mem _ edgeI) (mem _ edgeJ)
          | exact empty c01 (mem _ edgeJ) (mem _ edgeI)
          | exact empty c02 (mem _ edgeI) (mem _ edgeJ)
          | exact empty c02 (mem _ edgeJ) (mem _ edgeI)
          | exact empty c12 (mem _ edgeI) (mem _ edgeJ)
          | exact empty c12 (mem _ edgeJ) (mem _ edgeI)
          | exact empty c13 (mem _ edgeI) (mem _ edgeJ)
          | exact empty c13 (mem _ edgeJ) (mem _ edgeI)
          | exact empty c23 (mem _ edgeI) (mem _ edgeJ)
          | exact empty c23 (mem _ edgeJ) (mem _ edgeI)
          | exact exceptional (mem _ edgeI) (mem _ edgeJ)
          | exact exceptional (mem _ edgeJ) (mem _ edgeI)
      exact Odd29ThreeNoFans9.impossible G minimum margin stock roof P Q apart noStandard noDetour
        clique w (((physical 0 w).mp (hit (Finset.mem_inter.mp hw).1)).symm)
        (((physical 3 w).mp (hit (Finset.mem_inter.mp hw).2)).symm) covered eachSmall
    obtain ⟨good⟩ := double
    have pos (i : Fin 4) : (A i).val=Q.vertex i := congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    exact ⟨⟨good.first,good.last,good.gap,good.vertices,good.distinct,
      fun j=>by simpa only [row,pos] using good.starts j,
      fun j=>by simpa only [row,pos] using good.ends j⟩⟩

#print axioms split
end Erdos556External.Odd29ThreeDetourSplit9
