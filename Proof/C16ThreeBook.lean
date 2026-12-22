module
public meta import Lean.PrivateName
import all C16GuardKeep
import all Even22ThreeDetourSplit10
import all Odd36CrossCharge
import all OddWindowChord
import all Odd33NearCliqueBudget
import all C38ThreeNoFans
import all OddDiagonalGapBudget
import all Odd29Q3SingleBudget
import all C24Q3CoveredCut
import all C36CliqueAnchor
import all Even20ThreeCliqueSaturation
import all C32Q3BareKeep
import all Erdos556External.Even47DetourIncidence
import all C16Q3Core
import all Odd31ThreeDetour10

/-! Christian Hissibini, private. Three-edge detours with shifted safe contacts. -/
namespace Erdos556External.C16ThreeDetourSplit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 12000000
universe u

macro "c16ThreeFanFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "c16Even22SplitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22ThreeDetourSplit10 name.getId))

private theorem chord_count {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) :
    fourSum (fun r=>contacts Q (Q.vertex r))=6+
      2*((if G.Adj (Q.vertex 0) (Q.vertex 2) then 1 else 0)+
        (if G.Adj (Q.vertex 0) (Q.vertex 3) then 1 else 0)+
        (if G.Adj (Q.vertex 1) (Q.vertex 3) then 1 else 0)) :=
  (c16Even22SplitFact% Erdos556External.Even22ThreeDetourSplit10.chord_count) G Q

private theorem detour {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (absent : ¬OutsideExtension P Q)
    (middle : List V) (lo : 3≤middle.length) (hi : middle.length≤4)
    (once : (Q.vertex 0::(middle++[Q.vertex 3])).Nodup)
    (step : Erdos556Splices.Chain G.Adj (Q.vertex 0::(middle++[Q.vertex 3])))
    (clear : ∀ j v,v∈Q.vertex 0::(middle++[Q.vertex 3]) → P.vertex j≠v) : False := by
  let route := Q.vertex 0::(middle++[Q.vertex 3])
  have len : route.length=3+(middle.length-2)+1 := by simp [route];omega
  let R := Erdos556.IndexedPaths.ofList route ⟨once,step⟩ len
  apply absent
  refine ⟨middle.length-2,by omega,by omega,R,rfl,?_,?_⟩
  · change route[3+(middle.length-2)]'(by rw [len];omega)=Q.vertex 3
    rw [show route[3+(middle.length-2)] = route[middle.length+1] by
      apply getElem_congr rfl
      omega]
    change (middle++[Q.vertex 3])[middle.length]=Q.vertex 3
    rw [List.getElem_append_right (by omega)]
    simp
  · intro i j
    exact clear i _ (List.getElem_mem _)

def MixedExclusion {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) : Prop :=
  ∀ (b c : Exterior P Q apart), b≠c → ∀ (mirror wing rim : Bool),
    (G.Adj (Q.vertex 0) (Q.vertex 2) ↔ if mirror then False else wing=true) →
    (G.Adj (Q.vertex 1) (Q.vertex 3) ↔ if mirror then wing=true else False) →
    (G.Adj (Q.vertex 0) (Q.vertex 3) ↔ rim=true) →
    G.Adj (Q.vertex (if mirror then 1 else 0)) b.val.val →
    G.Adj (Q.vertex (if mirror then 3 else 2)) b.val.val →
    G.Adj (Q.vertex 0) c.val.val → G.Adj (Q.vertex 3) c.val.val → False

theorem split {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 1≤surplus)
    (long : 10≤p) (degreeFloor : 11≤δ) (stock : 15≤δ+surplus) (payment : 11≤links+surplus) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (3+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (absent : ¬ShortExteriorSplice.ExtendsBy P (15-p))
    (start finish : Fin (p+1)) (shape : start.val+7=finish.val ∨ (p=13 ∧ start.val+8=finish.val))
    (small : p=13 → start.val+7=finish.val → 12≤links+surplus)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex finish))
    (mixed : MixedExclusion G P Q apart) :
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
      let U := (((S 0∪S 1)∪S 2)∪S 3)
      let rest := (Finset.univ : Finset Z) \ U
      have restSize : U.card+rest.card=Fintype.card Z := by
        dsimp only [rest]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
        have limit := Finset.card_le_univ U
        omega
      have ledger := (c16ThreeFanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
      change (S 0).card+(S 1).card+(S 2).card+(S 3).card≤
        U.card+(S 0∩S 1).card+(S 0∩S 2).card+(S 0∩S 3).card+
          (S 1∩S 2).card+(S 1∩S 3).card+(S 2∩S 3).card at ledger
      have countAt (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
        (c16ThreeFanFact% Erdos556External.TwoPathExtension.filter_card) _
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
      have witness {r s : Fin 4} (pos : 0 < (S r∩S s).card) :
          ∃ z : Z,G.Adj (Q.vertex r) z.val.val ∧ G.Adj (Q.vertex s) z.val.val := by
        obtain ⟨z,mem⟩ := Finset.card_pos.mp pos
        obtain ⟨hr,hs⟩ := Finset.mem_inter.mp mem
        exact ⟨z,(physical _ _).1 (hit hr),(physical _ _).1 (hit hs)⟩
      have blockedConsecutive (r s : Fin 4) (step : r.val+1=s.val) (z : Z)
          (first : G.Adj (Q.vertex r) z.val.val) (last : G.Adj (Q.vertex s) z.val.val) : False :=
        consec (r:=r) (s:=s) step z ⟨(physical _ _).2 first,(physical _ _).2 last⟩
      have noMixed02 (h02 : 0 < (S 0∩S 2).card) (h03 : 0 < (S 0∩S 3).card) : False := by
        obtain ⟨x,x0,x2⟩ := witness h02
        obtain ⟨y,y0,y3⟩ := witness h03
        have distinct : x≠y := fun same=>blockedConsecutive 2 3 (by decide) y (same ▸ x2) y3
        have noC : ¬c := fun ch=>by have vanished := c02zero ch; omega
        exact mixed x y distinct false (decide a) (decide b)
          (by simp [a]) (by simpa [c] using noC) (by simp [b]) x0 x2 y0 y3
      have noMixed13 (h13 : 0 < (S 1∩S 3).card) (h03 : 0 < (S 0∩S 3).card) : False := by
        obtain ⟨x,x1,x3⟩ := witness h13
        obtain ⟨y,y0,y3⟩ := witness h03
        have distinct : x≠y := fun same=>blockedConsecutive 0 1 (by decide) y y0 (same ▸ x1)
        have noA : ¬a := fun ch=>by have vanished := c13zero ch; omega
        exact mixed x y distinct true (decide c) (decide b)
          (by simpa [a] using noA) (by simp [c]) (by simp [b]) x1 x3 y0 y3
      have noBothWings (h02 : 0 < (S 0∩S 2).card) (h13 : 0 < (S 1∩S 3).card) : False := by
        obtain ⟨x,x0,x2⟩ := witness h02
        obtain ⟨y,y1,y3⟩ := witness h13
        have different : x.val.val≠y.val.val :=
          fun same=>blockedConsecutive 0 1 (by decide) y
            (show G.Adj (Q.vertex 0) y.val.val from same ▸ x0) y1
        have distinctQ (i j : Fin 4) (ne : i≠j) : Q.vertex i≠Q.vertex j :=
          fun equal=>ne (Q.injective equal)
        have distinctZ (i : Fin 4) (z : Z) : Q.vertex i≠z.val.val :=
          fun equal=>z.property i (Subtype.ext equal)
        apply detour G P Q noDetour [x.val.val,Q.vertex 2,Q.vertex 1,y.val.val] (by simp) (by simp)
        · simp [List.nodup_cons,different,distinctZ,Ne.symm (distinctZ 2 x),Ne.symm (distinctZ 1 x),
            Ne.symm (distinctZ 3 x),Ne.symm (distinctZ 3 y),
            distinctQ 0 2 (by decide),distinctQ 0 1 (by decide),distinctQ 0 3 (by decide),
            distinctQ 2 1 (by decide),distinctQ 2 3 (by decide),distinctQ 1 3 (by decide)]
        · exact .cons x0 (.cons x2.symm (.cons (Q.step 1).symm
            (.cons y1 (.cons y3.symm (.single _)))))
        intro i v mem
        simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with e|e|e|e|e|e <;> subst v
        · exact apart i 0
        · exact x.val.property i
        · exact apart i 2
        · exact apart i 1
        · exact y.val.property i
        exact apart i 3
      have single : (S 0∩S 2).card+(S 0∩S 3).card+(S 1∩S 3).card≤1 := by
        by_cases h02 : 0 < (S 0∩S 2).card
        · by_cases h03 : 0 < (S 0∩S 3).card
          · exact False.elim (noMixed02 h02 h03)
          by_cases h13 : 0 < (S 1∩S 3).card
          · exact False.elim (noBothWings h02 h13)
          omega
        by_cases h03 : 0 < (S 0∩S 3).card
        · by_cases h13 : 0 < (S 1∩S 3).card
          · exact False.elim (noMixed13 h13 h03)
          omega
        omega
      let pScore := fourSum (fun r=>contacts P (Q.vertex r))
      let qScore := fourSum (fun r=>contacts Q (Q.vertex r))
      have numeric : p+4+surplus+rest.card ≤ pScore+qScore := by
        change 4*δ ≤ pScore+qScore+_ at normalizedQ
        omega
      have pTight : pScore+(p+4)/5≤p+4 := by simpa only [pScore,index] using pFormula
      have qMax : qScore≤12 := by simpa only [qScore,index] using qBound
      have cardD : Fintype.card ↥(rest : Set Z)=rest.card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
      have cut (r : Fin 4) (center : r=1 ∨ r=2)
          (clear : ∀ (s : Fin 4) (z : Z),r≠s → G.Adj (Q.vertex r) z.val.val →
          ¬G.Adj (Q.vertex s) z.val.val) : False := by
        have pSum : (∑ r : Fin 4,contacts P (Q.vertex r))=pScore := by simp [enum,pScore,fourSum,Nat.add_assoc]
        have paidKeep : ∃ keep : Finset (Fin (p+1)),pScore+qScore≤keep.card+links+surplus+1 ∧
            ∀ i ∈ keep,∀ z : ThreeSegmentFan.Exterior P Q apart,
              G.Adj (Q.vertex r) z.val.val → ¬G.Adj z.val.val (P.vertex i) := by
          by_cases cheap : qScore≤8
          · obtain ⟨keep,count,safety⟩ := C32Q3BareKeep.prepare G P Q apart noStandard r center
            rw [pSum] at count
            exact ⟨keep,by omega,safety⟩
          have raw := chord_count G Q
          change qScore=_ at raw
          have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
          have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
          have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
          have data : ∃ m : Fin 4,(∀ x y : Fin 4,C16GuardData.adj m x y → G.Adj (Q.vertex x) (Q.vertex y)) ∧
              qScore+C16GuardPlans.debt m p (finish.val-start.val)≤links+surplus+1 := by
            have classify :
                ((G.Adj (Q.vertex 0) (Q.vertex 2) ∧ G.Adj (Q.vertex 0) (Q.vertex 3) ∧
                  G.Adj (Q.vertex 1) (Q.vertex 3)) ∨
                 (G.Adj (Q.vertex 0) (Q.vertex 3) ∧ G.Adj (Q.vertex 1) (Q.vertex 3) ∧ qScore=10) ∨
                 (G.Adj (Q.vertex 0) (Q.vertex 2) ∧ G.Adj (Q.vertex 1) (Q.vertex 3) ∧ qScore=10) ∨
                 (G.Adj (Q.vertex 0) (Q.vertex 2) ∧ G.Adj (Q.vertex 0) (Q.vertex 3) ∧ qScore=10)) := by
              split at raw <;> split at raw <;> split at raw <;>
                first | omega | exact .inl ⟨by assumption,by assumption,by assumption⟩ |
                  exact .inr (.inl ⟨by assumption,by assumption,by omega⟩) |
                  exact .inr (.inr (.inl ⟨by assumption,by assumption,by omega⟩)) |
                  exact .inr (.inr (.inr ⟨by assumption,by assumption,by omega⟩))
            rcases classify with ⟨e02,e03,e13⟩|⟨e03,e13,score⟩|⟨e02,e13,score⟩|⟨e02,e03,score⟩
            · refine ⟨0,?_,?_⟩
              · intro x y v
                fin_cases x <;> fin_cases y <;>
                  first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e02 | exact e02.symm | exact e03 | exact e03.symm | exact e13 | exact e13.symm |
                    (exfalso;revert v;decide +kernel)
              rw [show C16GuardPlans.debt 0 p (finish.val-start.val)=
                (if p=13 ∧ finish.val-start.val=7 then 1 else 0) by simp [C16GuardPlans.debt]]
              split
              · rename_i h
                have paid := small h.1 (by omega)
                omega
              omega
            · refine ⟨1,?_,?_⟩
              · intro x y v
                fin_cases x <;> fin_cases y <;>
                  first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e03 | exact e03.symm | exact e13 | exact e13.symm |
                    (exfalso;revert v;decide +kernel)
              rw [show C16GuardPlans.debt 1 p (finish.val-start.val)=2 by simp [C16GuardPlans.debt]]
              omega
            · refine ⟨2,?_,?_⟩
              · intro x y v
                fin_cases x <;> fin_cases y <;>
                  first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e02 | exact e02.symm | exact e13 | exact e13.symm |
                    (exfalso;revert v;decide +kernel)
              rw [show C16GuardPlans.debt 2 p (finish.val-start.val)=2 by simp [C16GuardPlans.debt]]
              omega
            · refine ⟨3,?_,?_⟩
              · intro x y v
                fin_cases x <;> fin_cases y <;>
                  first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e02 | exact e02.symm | exact e03 | exact e03.symm |
                    (exfalso;revert v;decide +kernel)
              rw [show C16GuardPlans.debt 3 p (finish.val-start.val)=2 by simp [C16GuardPlans.debt]]
              omega
          obtain ⟨m,actual,debt⟩ := data
          obtain ⟨keep,count,safety⟩ := C16GuardKeep.prepare G minimum degreeFloor P Q apart absent noStandard
            long roof start finish shape enter leave m r center actual
          rw [pSum] at count
          exact ⟨keep,by omega,safety⟩
        obtain ⟨keep,keepCount,safety⟩ := paidKeep
        have cutSize : p+2+rest.card < links+keep.card := by omega
        have sparse := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex r) (fun i=>apart i r)
        have internal : contacts Q (Q.vertex r)≤3 := by simpa only [index] using each r
        have enough : contacts P (Q.vertex r)+contacts Q (Q.vertex r)<δ := by omega
        refine C24Q3CoveredCut.exclude G P Q apart minimum connected noDetour r center (rest : Set Z)
          enough ?_ keep safety covered (fun s z _=>clear s z) ?_
        · intro z adjacent hit
          have member := inS r z adjacent
          apply (Finset.mem_sdiff.mp hit).2
          simp only [U,Finset.mem_union]
          fin_cases r
          · exact Or.inl (Or.inl (Or.inl member))
          · exact Or.inl (Or.inl (Or.inr member))
          · exact Or.inl (Or.inr member)
          exact Or.inr member
        rwa [cardD]
      have tags (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      by_cases h13 : (S 1∩S 3).card=0
      · apply cut 1 (Or.inl rfl)
        intro s z ne hz other
        rcases tags s with rfl|rfl|rfl|rfl
        · exact noIn c01 z other hz
        · exact ne rfl
        · exact noIn c12 z hz other
        exact noIn h13 z hz other
      apply cut 2 (Or.inr rfl)
      intro s z ne hz other
      rcases tags s with rfl|rfl|rfl|rfl
      · exact noIn (show (S 0∩S 2).card=0 by omega) z other hz
      · exact noIn c12 z other hz
      · exact ne rfl
      exact noIn c23 z hz other
    obtain ⟨good⟩ := double
    have pos (i : Fin 4) : (A i).val=Q.vertex i := congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    exact ⟨⟨good.first,good.last,good.gap,good.vertices,good.distinct,
      fun j=>by simpa only [row,pos] using good.starts j,
      fun j=>by simpa only [row,pos] using good.ends j⟩⟩

#print axioms split
end Erdos556External.C16ThreeDetourSplit


namespace Erdos556External.C16ThreeDetourTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd31ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

macro "c16ThreeHistorical%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31ThreeDetour10 name.getId))

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (doubles : ∀ mode a b c d,C16Q3FanData.Choice (Odd31ThreeFanData.routeEdges mode a b c d))
    (mixedCases : ∀ mirror wing rim joined,C16Q3FanData.Choice (C16Q3FanData.mixedEdges mirror wing rim joined))
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 1 ≤ surplus)
    (degreeFloor : 11≤δ) (stock : 15≤δ+surplus)
    (payment : 11≤links+surplus) (long : 10 ≤ p) (roof : p≤13)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ShortExteriorSplice.ExtendsBy P (15-p))
    (start finish : Fin (p+1)) (shape : start.val+7=finish.val ∨ (p=13 ∧ start.val+8=finish.val))
    (small : p=13 → start.val+7=finish.val → 12≤links+surplus)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex finish)) :
    OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · by_contra noDetour
    have mixed : C16ThreeDetourSplit.MixedExclusion G P Q apart := by
      intro b c different mirror wing rim aLink dLink eLink b0 b2 c0 c3
      exact C16ThreeMixed.exclude G minimum margin degreeFloor stock long roof P Q apart noStandard noDetour start finish (by omega) enter leave mixedCases
        b c different mirror wing rim
        (by cases mirror <;> simp_all) (by cases mirror <;> simp_all)
        eLink.symm b0 b2 c0 c3
    obtain ⟨fan⟩ := C16ThreeDetourSplit.split G minimum margin one long degreeFloor stock payment roof P Q apart connected
      noStandard noDetour absent start finish shape small enter leave mixed
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b≠c := fun same=>(by decide : (0 : Fin 2)≠1) (fan.distinct same)
    let T := liftOutside P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have sparse (z : Exterior P Q apart) : contacts Q z.val.val≤2 := by
      have degree := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        T noLift z.val z.property
      change 2*contacts Q z.val.val≤5 at degree
      omega
    have separation : fan.first≠fan.last := fun same=>by have gap := fan.gap; rw [same] at gap; omega
    have inRange : 0 ≤ fan.first.val ∧ fan.first.val+1 < fan.last.val ∧ fan.last.val≤0+3 := by
      have gap := fan.gap
      have high := fan.last.isLt
      omega
    obtain ⟨mode,first,last⟩ :=
      Odd35LowWitness.classify_ends (by decide : 0+3≤3) fan.first fan.last inRange
    have first' : (ends (q:=3) 0 mode).1=fan.first := first
    have last' : (ends (q:=3) 0 mode).2=fan.last := last
    have bLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) b.val.val := by
      rw [first',last']
      exact (c16ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 0) (fan.ends 0) (sparse b) r
    have cLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) c.val.val := by
      rw [first',last']
      exact (c16ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 1) (fan.ends 1) (sparse c) r
    let a := decide (G.Adj (Q.vertex 0) (Q.vertex 2))
    let d := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
    let e := decide (G.Adj (Q.vertex 0) (Q.vertex 3))
    let f := decide (G.Adj b.val.val c.val.val)
    have aLink : a=true ↔ G.Adj (Q.vertex 0) (Q.vertex 2) := Iff.of_eq decide_eq_true_eq
    have dLink : d=true ↔ G.Adj (Q.vertex 1) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have eLink : e=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have fLink : f=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
    exact C16Q3FanExecute.exclude G minimum margin degreeFloor stock long roof P Q apart noStandard noDetour start finish (by omega) enter leave b c
      distinct _ ((c16ThreeHistorical% Erdos556External.Odd31ThreeDetour10.guarded_edges)
        G P Q apart b c mode bLinks cLinks a d e f aLink dLink eLink fLink)
      (doubles mode a d e f)
  · obtain ⟨d,lo,hi,T,first,last⟩ := Classical.byContradiction noStandard
    exact False.elim (absent ⟨d,lo,by omega,T,first,last⟩)

#print axioms extend
end Erdos556External.C16ThreeDetourTransport


namespace Erdos556External.C16ThreeDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 1 ≤ surplus)
    (degreeFloor : 11≤δ) (stock : 15≤δ+surplus)
    (payment : 11≤links+surplus) (long : 10 ≤ p) (roof : p≤13)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬ShortExteriorSplice.ExtendsBy P (15-p))
    (start finish : Fin (p+1)) (shape : start.val+7=finish.val ∨ (p=13 ∧ start.val+8=finish.val))
    (small : p=13 → start.val+7=finish.val → 12≤links+surplus)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex finish)) :
    OutsideExtension P Q :=
  C16ThreeDetourTransport.extend G (fun mode a b c d => C16Q3FanChoices.choose mode a b c d)
    (fun mirror wing rim joined => C16Q3FanChoices.mixed mirror wing rim joined)
    minimum margin one degreeFloor stock payment long roof connected P Q apart absent start finish shape small enter leave

#print axioms extend
end Erdos556External.C16ThreeDetour
