module
public meta import Lean.PrivateName
import all Even22ThreeDetourSplit10
import all Odd36CrossCharge
import all OddWindowChord
import all Odd33NearCliqueBudget
import all Odd24ExpandedThreeNoFans
import all OddDiagonalGapBudget
import all Odd29Q3SingleBudget
import all Odd26ExpandedQ3NoFansCut
import all Even20ThreeCliqueSaturation
import all C38ThreeMixedFan
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. Three-edge detours at margin seven. -/
namespace Erdos556External.Odd23ExpandedThreeDetourSplit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 5500000
universe u

macro "c38ThreeFanFact%" name:ident : term =>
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
    (c38ThreeFanFact% Erdos556External.TwoPathExtension.filter_card) _
  omega

macro "even22SplitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22ThreeDetourSplit10 name.getId))

private theorem chord_count {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) :
    fourSum (fun r=>contacts Q (Q.vertex r))=6+
      2*((if G.Adj (Q.vertex 0) (Q.vertex 2) then 1 else 0)+
        (if G.Adj (Q.vertex 0) (Q.vertex 3) then 1 else 0)+
        (if G.Adj (Q.vertex 1) (Q.vertex 3) then 1 else 0)) :=
  (even22SplitFact% Erdos556External.Even22ThreeDetourSplit10.chord_count) G Q

private theorem almost_complete {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4)
    (rich : 10≤fourSum (fun r=>contacts Q (Q.vertex r))) :
    ∃ u v : Fin 4,u≠v ∧ ∀ a b,a≠b→¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))→G.Adj (Q.vertex a) (Q.vertex b) := by
  classical
  let e02 := G.Adj (Q.vertex 0) (Q.vertex 2)
  let e03 := G.Adj (Q.vertex 0) (Q.vertex 3)
  let e13 := G.Adj (Q.vertex 1) (Q.vertex 3)
  have original : 10≤6+2*((if e02 then 1 else 0)+(if e03 then 1 else 0)+(if e13 then 1 else 0)) := by
    convert rich using 1
    exact (chord_count G Q).symm
  have enough (u v : Fin 4) (ne : u≠v)
      (p02 : ¬(((0 : Fin 4)=u ∧ (2 : Fin 4)=v) ∨ (0=v ∧ 2=u))→e02)
      (p03 : ¬(((0 : Fin 4)=u ∧ (3 : Fin 4)=v) ∨ (0=v ∧ 3=u))→e03)
      (p13 : ¬(((1 : Fin 4)=u ∧ (3 : Fin 4)=v) ∨ (1=v ∧ 3=u))→e13) :
      ∃ u v : Fin 4,u≠v ∧ ∀ a b,a≠b→¬((a=u ∧ b=v) ∨ (a=v ∧ b=u))→G.Adj (Q.vertex a) (Q.vertex b) := by
    refine ⟨u,v,ne,?_⟩
    intro a b ne openEdge
    have flip : ¬((b=u ∧ a=v) ∨ (b=v ∧ a=u)) := by tauto
    have o (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases o a with rfl|rfl|rfl|rfl <;> rcases o b with rfl|rfl|rfl|rfl
    · exact False.elim (ne rfl)
    · exact Q.step 0
    · exact p02 openEdge
    · exact p03 openEdge
    · exact (Q.step 0).symm
    · exact False.elim (ne rfl)
    · exact Q.step 1
    · exact p13 openEdge
    · exact (p02 flip).symm
    · exact (Q.step 1).symm
    · exact False.elim (ne rfl)
    · exact Q.step 2
    · exact (p03 flip).symm
    · exact (p13 flip).symm
    · exact (Q.step 2).symm
    exact False.elim (ne rfl)
  by_cases q02 : e02
  · by_cases q03 : e03
    · exact enough 1 3 (by decide) (fun _=>q02) (fun _=>q03) (fun no=>False.elim (no (Or.inl ⟨rfl,rfl⟩)))
    have q13 : e13 := by by_contra z; simp [q02,q03,z] at original
    exact enough 0 3 (by decide) (fun _=>q02) (fun no=>False.elim (no (Or.inl ⟨rfl,rfl⟩))) (fun _=>q13)
  have q03 : e03 := by by_contra z; by_cases r : e13 <;> simp [q02,z,r] at original
  have q13 : e13 := by by_contra z; simp [q02,q03,z] at original
  exact enough 0 2 (by decide) (fun no=>False.elim (no (Or.inl ⟨rfl,rfl⟩))) (fun _=>q03) (fun _=>q13)

theorem split {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (long : 14≤p) (floor : 30≤δ) (more : δ<37 → 9≤surplus) (stock : 39≤δ+surplus)
    (border : surplus=6 → 36≤δ) (payment : 30≤links+surplus) (roof : p≤44)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (3+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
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
    have index (i : Fin 4) : (A i).val=Q.vertex i :=
      congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    have diagonal := OddDiagonalGapBudget.total G P Q apart noStandard
    have enum : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    have pFormula : fourSum (fun r=>contacts P (A r).val)+(p+4)/5≤p+4 := by
      simp [enum] at diagonal
      unfold fourSum
      simp only [index]
      omega
    have pBound : fourSum (fun r=>contacts P (A r).val)≤p+1 := by omega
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
      have normalized : 4*δ≤fourSum (fun r=>contacts P (A r).val)+
          fourSum (fun r=>contacts Q (A r).val)+
          (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
            Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) := by
        unfold fourSum at counted ⊢
        dsimp only at counted ⊢
        rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
          exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
        exact counted
      change Fintype.card V=p+5+Fintype.card Z at order
      let a := G.Adj (Q.vertex 0) (Q.vertex 2)
      let b := G.Adj (Q.vertex 0) (Q.vertex 3)
      let c := G.Adj (Q.vertex 1) (Q.vertex 3)
      have parity : fourSum (fun r=>contacts Q (Q.vertex r))=6+
          2*((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)) := chord_count G Q
      have localQ : 8≤fourSum (fun r=>contacts Q (Q.vertex r)) := by
        simp only [index] at normalized
        simp only [index] at pBound
        omega
      have block (two : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) :
          fourSum (fun r=>contacts P (A r).val)≤4*((p+5)/5) := by
        have window : ∀ start,(Odd29BlockPartition.block G P Q.vertex start 5).card≤4 := by
          rcases two with ⟨ea,eb⟩|⟨ea,ec⟩|⟨eb,ec⟩
          · exact Odd29Q3SingleBudget.chords02_03_window G P Q apart noStandard ea eb
          · exact Odd29Q3SingleBudget.chords02_13_window G P Q apart noStandard ea ec
          exact Odd29Q3SingleBudget.chords03_13_window G P Q apart noStandard eb ec
        have pay := Odd29BlockPartition.two_lengths (k₁:=(p+5)/5) (k₂:=0)
          (w₁:=5) (w₂:=5) (c₁:=4) (c₂:=4) G P Q.vertex (by decide) (by decide)
          (by omega) window window
        simp [enum] at pay
        unfold fourSum
        simp only [index]
        omega
      let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
      have hit {r : Fin 4} {z : Z} (mem : z∈S r) : row r z := (Finset.mem_filter.mp mem).2
      have nil (r s : Fin 4) (closed : ∀ z,¬(row r z ∧ row s z)) : (S r∩S s).card=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z mem
        obtain ⟨lr,ls⟩ := Finset.mem_inter.mp mem
        exact closed z ⟨hit lr,hit ls⟩
      have consec {r s : Fin 4} (step : r.val+1=s.val) (z : Z) : ¬(row r z ∧ row s z) :=
        consecutive_disjoint G P Q apart noDetour h room r s step z
      have dis02 (has : c) (z : Z) : ¬(row 0 z ∧ row 2 z) := fun ⟨first,last⟩=>noLift
        (OddWindowChord.extend_right symmetric T (i:=0) (j:=2) (by decide) (by decide)
          z.val z.property first last.symm has)
      have dis13 (has : a) (z : Z) : ¬(row 1 z ∧ row 3 z) := fun ⟨first,last⟩=>noLift
        (OddWindowChord.extend_left symmetric T (i:=1) (j:=3) (by decide) (by decide) (by decide)
          z.val z.property first last.symm has)
      have atMostOne (u v : Fin 4) (gap : u.val+1<v.val) : (S u∩S v).card≤1 := by
        by_contra! larger
        let U := {z : Z // z∈S u∩S v}
        have eq : Fintype.card U=(S u∩S v).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
        obtain ⟨select⟩ : Nonempty (Fin 2 ↪ U) :=
          Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,eq] using
            (show 2≤(S u∩S v).card by omega))
        exact absence ⟨⟨u,v,gap,fun i=>(select i).val,fun _ _ eq=>select.injective (Subtype.ext eq),
          fun i=>hit (Finset.mem_inter.mp (select i).property).1,
          fun i=>hit (Finset.mem_inter.mp (select i).property).2⟩⟩
      have c01 := nil 0 1 (consec (by decide))
      have c12 := nil 1 2 (consec (by decide))
      have c23 := nil 2 3 (consec (by decide))
      have c03 := atMostOne 0 3 (by decide)
      have c02 := atMostOne 0 2 (by decide)
      have c13 := atMostOne 1 3 (by decide)
      have c02zero (has : c) : (S 0∩S 2).card=0 := nil 0 2 (dis02 has)
      have c13zero (has : a) : (S 1∩S 3).card=0 := nil 1 3 (dis13 has)
      have overlap (has : a ∨ c) : (S 0∩S 2).card+(S 1∩S 3).card≤1 := by
        rcases has with has|has
        · have second := c13zero has
          omega
        have first := c02zero has
        omega
      let U := (((S 0∪S 1)∪S 2)∪S 3)
      let rest := (Finset.univ : Finset Z) \ U
      have restSize : U.card+rest.card=Fintype.card Z := by
        dsimp only [rest]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
        have limit := Finset.card_le_univ U
        omega
      have ledger := (c38ThreeFanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
      change (S 0).card+(S 1).card+(S 2).card+(S 3).card≤
        U.card+(S 0∩S 1).card+(S 0∩S 2).card+(S 0∩S 3).card+
          (S 1∩S 2).card+(S 1∩S 3).card+(S 2∩S 3).card at ledger
      have countAt (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
        (c38ThreeFanFact% Erdos556External.TwoPathExtension.filter_card) _
      rw [countAt 0,countAt 1,countAt 2,countAt 3] at normalized
      have normalizedQ : 4*δ≤fourSum (fun r=>contacts P (A r).val)+
          fourSum (fun r=>contacts Q (Q.vertex r))+
          ((S 0).card+(S 1).card+(S 2).card+(S 3).card) := by
        simpa only [index] using normalized
      have physical (r : Fin 4) (z : Z) : row r z ↔ G.Adj (Q.vertex r) z.val.val := by
        change G.Adj (A r).val z.val.val ↔ _
        rw [index]
      have covered (z : Z) (outsideRest : z∉rest) : ∃ r,G.Adj (Q.vertex r) z.val.val := by
        have mem : z∈U := by
          by_contra no
          exact outsideRest (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩)
        simp only [U,Finset.mem_union] at mem
        rcases mem with ((mem|mem)|mem)|mem
        · exact ⟨0,(physical _ _).1 (hit mem)⟩
        · exact ⟨1,(physical _ _).1 (hit mem)⟩
        · exact ⟨2,(physical _ _).1 (hit mem)⟩
        exact ⟨3,(physical _ _).1 (hit mem)⟩
      have inS (r : Fin 4) (z : Z) (e : G.Adj (Q.vertex r) z.val.val) : z∈S r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(physical _ _).2 e⟩
      have noIn {r s : Fin 4} (empty : (S r∩S s).card=0) (z : Z)
          (u : G.Adj (Q.vertex r) z.val.val) (v : G.Adj (Q.vertex s) z.val.val) : False :=
        Finset.notMem_empty z ((Finset.card_eq_zero.mp empty) ▸ Finset.mem_inter.mpr ⟨inS r z u,inS s z v⟩)
      have cut (r : Fin 4) (center : r=1 ∨ r=2) (B : Finset Z)
          (compact : p≤21) (fewB : B.card≤1) (few : p+2+rest.card+B.card<links)
          (clear : ∀ (s : Fin 4) (z : Z),z∉B → r≠s →
            G.Adj (Q.vertex r) z.val.val → ¬G.Adj (Q.vertex s) z.val.val) : False := by
        let D := rest∪B
        have cap : D.card≤rest.card+B.card := Finset.card_union_le _ _
        have dSize : Fintype.card ↥(D : Set Z)=D.card := Fintype.card_of_subtype D (fun _=>Iff.rfl)
        have localQCap : fourSum (fun r=>contacts Q (Q.vertex r))≤12 := by
          simpa only [index] using qBound
        exact Odd26ExpandedQ3NoFansCut.exclude G P Q apart minimum connected noDetour r center
          (D : Set Z) (by rw [dSize]; omega)
          (fun z no=>covered z (fun hit=>no (Finset.mem_union_left _ hit)))
          (fun s z no=>clear s z (fun hit=>no (Finset.mem_union_right _ hit)))
          (by rw [dSize]; omega)
      have largeP (notSmall : ¬p≤21) :
          (fourSum (fun r=>contacts P (A r).val))+1≤p := by omega
      have scoreMax : fourSum (fun r=>contacts Q (Q.vertex r))≤12 := by
        simpa only [index] using qBound
      have scoreTen (notFull : ¬(a∧b∧c)) : fourSum (fun r=>contacts Q (Q.vertex r))≤10 := by
        by_cases hasA : a <;> by_cases hasB : b <;> by_cases hasC : c <;>
          simp [hasA,hasB,hasC] at parity notFull <;> omega
      have clique_of (full : 12≤fourSum (fun r=>contacts Q (Q.vertex r))) :
          ∀ i j,i≠j→G.Adj (Q.vertex i) (Q.vertex j) := by
        have cap (i : Fin 4) : contacts Q (Q.vertex i)≤3 := by rw [←index];exact each i
        have c₀ := cap 0
        have c₁ := cap 1
        have c₂ := cap 2
        have c₃ := cap 3
        unfold fourSum at full
        dsimp only at full
        have richAt (r : Fin 4) : 3≤contacts Q (Q.vertex r) := by
          have enum : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
          rcases enum with rfl|rfl|rfl|rfl <;> omega
        intro i j ne
        exact full_of_three G Q ne (richAt i)
      have commonImpossible (clique : ∀ i j,i≠j→G.Adj (Q.vertex i) (Q.vertex j))
          (c02 : (S 0∩S 2).card=0) (c13 : (S 1∩S 3).card=0)
          (common : 0<(S 0∩S 3).card) (enough : 37≤δ)
          (rests : rest.card≤1 ∨ p≤21 ∧ rest.card≤2) : False := by
        have one : (S 0∩S 3).card=1 := by omega
        obtain ⟨w,hw⟩ := Finset.card_pos.mp common
        have eachSmall (z : Z) (away : z≠w) : contacts Q z.val.val≤1 := by
          let hits := (Finset.univ : Finset (Fin 4)).filter (fun r=>G.Adj z.val.val (Q.vertex r))
          have count : contacts Q z.val.val=hits.card :=
            (c38ThreeFanFact% Erdos556External.TwoPathExtension.filter_card) _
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
        let M := {z : Z // ∀ i,¬G.Adj z.val.val (Q.vertex i)}
        let assign (z : M) : ↥rest := ⟨z.val,by
          by_contra outside
          obtain ⟨i,hit⟩ := covered z.val outside
          exact z.property i hit.symm⟩
        have miss := Fintype.card_le_of_injective assign (fun _ _ same=>
          Subtype.ext (congrArg (fun u : ↥rest=>u.val) same))
        rw [Fintype.card_coe] at miss
        have missBound : Fintype.card M≤1 ∨ p≤21 ∧ Fintype.card M≤2 := by
          rcases rests with one|⟨small,two⟩
          · exact Or.inl (by omega)
          exact Or.inr ⟨small,by omega⟩
        exact Odd24ExpandedThreeNoFans.impossible G minimum (by omega) enough (by omega) P Q apart noStandard noDetour
          clique w (((physical 0 w).mp (hit (Finset.mem_inter.mp hw).1)).symm)
          (((physical 3 w).mp (hit (Finset.mem_inter.mp hw).2)).symm) missBound eachSmall
      have compactP (compact : p≤21) : fourSum (fun r=>contacts P (A r).val)≤20 := by omega
      by_cases compact : p≤21
      · have capP := compactP compact
        by_cases hasA : a
        · have none13 := c13zero hasA
          have few : p+2+rest.card+(∅ : Finset Z).card<links := by
            by_cases hasC : c
            · have none02 := c02zero hasC
              simp only [Finset.card_empty]
              by_cases hasB : b
              · by_contra! costly
                have full : 12≤fourSum (fun r=>contacts Q (Q.vertex r)) := by
                  simp [hasA,hasB,hasC] at parity
                  omega
                exact commonImpossible (clique_of full) none02 none13 (by omega) (by omega)
                  (Or.inr ⟨compact,by omega⟩)
              have small := scoreTen (fun h=>hasB h.2.1)
              omega
            have small := scoreTen (fun h=>hasC h.2.2)
            simp only [Finset.card_empty]
            omega
          apply cut 1 (Or.inl rfl) ∅ compact (by simp) few
          intro s z _ unequal left right
          have options : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
          rcases options with rfl|rfl|rfl|rfl
          · exact noIn c01 z right left
          · exact unequal rfl
          · exact noIn c12 z left right
          exact noIn none13 z left right
        by_cases hasC : c
        · have none02 := c02zero hasC
          have small := scoreTen (fun h=>hasA h.1)
          have few : p+2+rest.card+(∅ : Finset Z).card<links := by
            simp only [Finset.card_empty]
            omega
          apply cut 2 (Or.inr rfl) ∅ compact (by simp) few
          intro s z _ unequal left right
          have options : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
          rcases options with rfl|rfl|rfl|rfl
          · exact noIn none02 z right left
          · exact noIn c12 z right left
          · exact unequal rfl
          exact noIn c23 z left right
        have small : fourSum (fun r=>contacts Q (Q.vertex r))≤8 := by
          by_cases hasB : b <;> simp [hasA,hasB,hasC] at parity <;> omega
        have few : p+2+rest.card+(S 1∩S 3).card<links := by omega
        apply cut 1 (Or.inl rfl) (S 1∩S 3) compact c13 few
        intro s z exclude unequal left right
        have options : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
        rcases options with rfl|rfl|rfl|rfl
        · exact noIn c01 z right left
        · exact unequal rfl
        · exact noIn c12 z left right
        exact exclude (Finset.mem_inter.mpr ⟨inS 1 z left,inS 3 z right⟩)
      have large := largeP compact
      by_cases allChords : a∧b∧c
      · obtain ⟨hasA,hasB,hasC⟩ := allChords
        have paid := block (Or.inl ⟨hasA,hasB⟩)
        have c02 := c02zero hasC
        have c13 := c13zero hasA
        have full : 12≤fourSum (fun r=>contacts Q (Q.vertex r)) := by
          simp [hasA,hasB,hasC] at parity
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
        by_cases common : 0<(S 0∩S 3).card
        · exact commonImpossible clique c02 c13 common (by omega) (Or.inl (by omega))
        have tight : p=25 := by omega
        have sure : ∀ z : Z,∃ i,G.Adj z.val.val (Q.vertex i) := by
          intro z
          obtain ⟨i,hit⟩ := covered z (by
            have zero : rest.card=0 := by omega
            rw [Finset.card_eq_zero.mp zero]
            exact Finset.notMem_empty z)
          exact ⟨i,hit.symm⟩
        have paidP : p-1≤fourSum (fun r=>contacts P (Q.vertex r)) := by
          simp only [index] at normalizedQ
          omega
        subst p
        exact Even20ThreeCliqueSaturation.exclude G minimum (border (by omega)) P Q apart noStandard clique sure paidP
      have ten := scoreTen allChords
      have more : 9≤fourSum (fun r=>contacts Q (Q.vertex r)) := by omega
      have two : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c) := by
        by_cases hasA : a <;> by_cases hasB : b <;> by_cases hasC : c <;>
          simp [hasA,hasB,hasC] at parity ⊢ <;> omega
      have bothSides : ¬(a∧c) := by
        intro ⟨hasA,hasC⟩
        have none02 := c02zero hasC
        have none13 := c13zero hasA
        omega
      have hasB : b := two.elim And.right (fun h=>h.elim (fun impossible=>(bothSides impossible).elim) And.left)
      have either : a∨c := two.elim (fun h=>Or.inl h.1) (fun h=>h.elim (fun left=>Or.inl left.1) (fun right=>Or.inr right.2))
      have someEnds : 0<(S 0∩S 3).card := by have total := overlap either; omega
      obtain ⟨v,hv⟩ := Finset.card_pos.mp someEnds
      have v0 := (physical 0 v).1 (hit (Finset.mem_inter.mp hv).1)
      have v3 := (physical 3 v).1 (hit (Finset.mem_inter.mp hv).2)
      rcases either with hasA|hasC
      · have hasNotC : ¬c := fun h=>bothSides ⟨hasA,h⟩
        have none13 := c13zero hasA
        have some02 : 0<(S 0∩S 2).card := by omega
        obtain ⟨w,hw⟩ := Finset.card_pos.mp some02
        have w0 := (physical 0 w).1 (hit (Finset.mem_inter.mp hw).1)
        have w2 := (physical 2 w).1 (hit (Finset.mem_inter.mp hw).2)
        have distinct : w≠v := fun eq=>noIn c23 w w2 (eq.symm ▸ v3)
        exact C38ThreeMixedFan.exclude G minimum margin six stock long P Q apart noStandard noDetour w v
          distinct false (by simpa using hasA) (by simpa using hasNotC) hasB w0 w2 v0 v3
      have hasNotA : ¬a := fun h=>bothSides ⟨h,hasC⟩
      have none02 := c02zero hasC
      have some13 : 0<(S 1∩S 3).card := by omega
      obtain ⟨w,hw⟩ := Finset.card_pos.mp some13
      have w1 := (physical 1 w).1 (hit (Finset.mem_inter.mp hw).1)
      have w3 := (physical 3 w).1 (hit (Finset.mem_inter.mp hw).2)
      have distinct : w≠v := fun eq=>noIn c01 w (eq.symm ▸ v0) w1
      exact C38ThreeMixedFan.exclude G minimum margin six stock long P Q apart noStandard noDetour w v
        distinct true (by simpa using hasNotA) (by simpa using hasC) hasB w1 w3 v0 v3
    obtain ⟨good⟩ := double
    have pos (i : Fin 4) : (A i).val=Q.vertex i := congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    exact ⟨⟨good.first,good.last,good.gap,good.vertices,good.distinct,
      fun j=>by simpa only [row,pos] using good.starts j,
      fun j=>by simpa only [row,pos] using good.ends j⟩⟩

#print axioms split
end Erdos556External.Odd23ExpandedThreeDetourSplit
