module
public meta import Lean.PrivateName
import all Even22ThreeDetourSplit10
import all Odd36CrossCharge
import all OddWindowChord
import all Odd33NearCliqueBudget
import all C38ThreeNoFans
import all OddDiagonalGapBudget
import all Odd29Q3SingleBudget
import all C36Q3NoFansCut
import all C36CliqueAnchor
import all Even20ThreeCliqueSaturation
import all C32Q3BareKeep
import all Erdos556External.Even47DetourIncidence
import all C45ThreeMixed
import all Odd31ThreeDetour10
import all C45Q3FanChoices
import all Erdos556External.ShortOutsideEight
import all C45ShortenNine
import all Erdos556External.BicycleLengthBound
import Lean
import all Odd37CloseDetour15
import all C33Table
import all C30AugmentedBlockRoutes
import all C33SecondEar
import all C33Basis
import all Odd36CloseDetour14
import all Even22OrdinaryShort
import all C33Fourth
import all C33Weak
import all C33Fifth
import all C33Sixth

-- C33ThreeDetourSplit
section
/-! Christian Hissibini, private. Three-edge detours with shifted safe contacts. -/
namespace Erdos556External.C33ThreeDetourSplit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
universe u

macro "c33ThreeFanFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "c33Even22SplitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22ThreeDetourSplit10 name.getId))

private theorem chord_count {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) :
    fourSum (fun r=>contacts Q (Q.vertex r))=6+
      2*((if G.Adj (Q.vertex 0) (Q.vertex 2) then 1 else 0)+
        (if G.Adj (Q.vertex 0) (Q.vertex 3) then 1 else 0)+
        (if G.Adj (Q.vertex 1) (Q.vertex 3) then 1 else 0)) :=
  (c33Even22SplitFact% Erdos556External.Even22ThreeDetourSplit10.chord_count) G Q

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
    (long : 16≤p) (stock : 29≤δ+surplus) (payment : 19≤links+surplus) (roof : p≤30)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (3+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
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
      have ledger := (c33ThreeFanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
      change (S 0).card+(S 1).card+(S 2).card+(S 3).card≤
        U.card+(S 0∩S 1).card+(S 0∩S 2).card+(S 0∩S 3).card+
          (S 1∩S 2).card+(S 1∩S 3).card+(S 2∩S 3).card at ledger
      have countAt (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
        (c33ThreeFanFact% Erdos556External.TwoPathExtension.filter_card) _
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
      have pMax : pScore ≤ p+1 := by simpa only [pScore,index] using pBound
      have pTight : pScore+(p+4)/5≤p+4 := by simpa only [pScore,index] using pFormula
      have qMax : qScore≤12 := by simpa only [qScore,index] using qBound
      have cardD : Fintype.card ↥(rest : Set Z)=rest.card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
      have cut (r : Fin 4) (center : r=1 ∨ r=2)
          (clear : ∀ (s : Fin 4) (z : Z),r≠s → G.Adj (Q.vertex r) z.val.val →
          ¬G.Adj (Q.vertex s) z.val.val) : False := by
        obtain ⟨keep,keepCount,safety⟩ := C32Q3BareKeep.prepare G P Q apart noStandard r center
        have pSum : (∑ r : Fin 4,contacts P (Q.vertex r))=pScore := by simp [enum,pScore,fourSum,Nat.add_assoc]
        rw [pSum] at keepCount
        have cutSize : p+2+rest.card < links+keep.card := by omega
        have sparse := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex r) (fun i=>apart i r)
        have internal : contacts Q (Q.vertex r)≤3 := by simpa only [index] using each r
        have enough : contacts P (Q.vertex r)+contacts Q (Q.vertex r)+Fintype.card ↥(rest : Set Z)<δ := by
          rw [cardD]
          omega
        apply C36Q3NoFansCut.exclude G P Q apart minimum connected noDetour r center (rest : Set Z) enough keep
        · exact safety
        · exact covered
        · exact fun s z _=>clear s z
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
end Erdos556External.C33ThreeDetourSplit
end

-- C33ThreeDetourTransport
section
namespace Erdos556External.C33ThreeDetourTransport
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd31ThreeFanData
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 0
universe u

macro "c33ThreeHistorical%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31ThreeDetour10 name.getId))

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (doubles : ∀ mode a b c d,C45Q3FanExecute.Choice.{u} (Odd31ThreeFanData.routeEdges mode a b c d))
    (mixedCases : ∀ mirror wing rim joined,C45Q3FanExecute.Choice.{u} (C45Q3FanExecute.mixedEdges mirror wing rim joined))
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 5 ≤ surplus)
    (stock : 29≤δ+surplus)
    (payment : 19 ≤ links+surplus) (long : 16 ≤ p) (roof : p≤30)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  have anchors (small : surplus≤2) : ∃ a b : Fin (p+1),a.val+8=b.val ∧
      G.Adj (Q.vertex 0) (P.vertex a) ∧ G.Adj (Q.vertex 3) (P.vertex b) := by
    exact False.elim (by omega)
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    have mixed : C33ThreeDetourSplit.MixedExclusion G P Q apart := by
      intro b c different mirror wing rim aLink dLink eLink b0 b2 c0 c3
      exact C45ThreeMixed.exclude G minimum margin one (by omega) long (by omega) P Q apart noStandard noDetour anchors mixedCases
        b c different mirror wing rim
        (by cases mirror <;> simp_all) (by cases mirror <;> simp_all)
        eLink.symm b0 b2 c0 c3
    obtain ⟨fan⟩ := C33ThreeDetourSplit.split G minimum margin (by omega) long stock payment roof P Q apart connected
      noStandard noDetour mixed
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
      exact (c33ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 0) (fan.ends 0) (sparse b) r
    have cLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) c.val.val := by
      rw [first',last']
      exact (c33ThreeHistorical% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        separation (fan.starts 1) (fan.ends 1) (sparse c) r
    let a := decide (G.Adj (Q.vertex 0) (Q.vertex 2))
    let d := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
    let e := decide (G.Adj (Q.vertex 0) (Q.vertex 3))
    let f := decide (G.Adj b.val.val c.val.val)
    have aLink : a=true ↔ G.Adj (Q.vertex 0) (Q.vertex 2) := Iff.of_eq decide_eq_true_eq
    have dLink : d=true ↔ G.Adj (Q.vertex 1) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have eLink : e=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have fLink : f=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
    exact C45Q3FanExecute.exclude G minimum margin one (by omega) long (by omega) P Q apart noStandard noDetour anchors b c
      distinct _ ((c33ThreeHistorical% Erdos556External.Odd31ThreeDetour10.guarded_edges)
        G P Q apart b c mode bLinks cLinks a d e f aLink dLink eLink fLink)
      (doubles mode a d e f)
  · exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.C33ThreeDetourTransport
end

-- C33ThreeDetour
section
namespace Erdos556External.C33ThreeDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 0
universe u

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ ≤ degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (one : 5 ≤ surplus)
    (stock : 29≤δ+surplus)
    (payment : 19 ≤ links+surplus) (long : 16 ≤ p) (roof : p≤30)
    (connected : ∀ D : Set V,D.ncard < links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  C33ThreeDetourTransport.extend G C45Q3FanChoices.choose C45Q3FanChoices.mixed
    minimum margin one (by omega) payment long roof connected P Q apart

#print axioms extend
end Erdos556External.C33ThreeDetour
end

-- C33ShortenEight
section
/-! Christian Hissibini, private. Reduction to eight edges at surplus one. -/

namespace Erdos556External.C33ShortenEight
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 0

macro "c33OrdinaryEightFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ShortOutsideEight name.getId))

private abbrev Band := (c33OrdinaryEightFact% Erdos556External.ShortOutsideEight.Band)

theorem shorten_eight {V:Type u} [Fintype V] {p q δ:Nat} (G:SimpleGraph V)
    (minimumDegree:∀v,δ ≤ TwoPathExtension.degree G.Adj v)
    (margin : Fintype.card V+1≤4*δ) (stock : 23≤δ) (pLong : 16≤p) (roof : p≤30)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (long:3 ≤ q)
    (apart:∀i j,P.vertex i≠Q.vertex j) (absent:¬Extends P):
    ∃r:Nat,3 ≤ r ∧ r ≤ 8 ∧ ∃R:Path G.Adj (r+1),
      R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
      R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
      ∀i j,P.vertex i≠R.vertex j := by
  classical
  let allowed:V → Prop:=fun v=>∀i,P.vertex i≠v
  have inhabit:∃k,(shortFact% Erdos556External.ShortOutsidePath.Eligible) G.Adj allowed
      (Q.vertex ⟨0,by omega⟩) (Q.vertex ⟨q,by omega⟩) k:=⟨q,long,Q,rfl,rfl,fun j i=>apart i j⟩
  obtain ⟨k,⟨lower,T,first,last,inside⟩,minimal⟩:=
    (shortFact% Erdos556External.ShortOutsidePath.recruit_minimum) inhabit
  have noP:∀i j,P.vertex i≠T.vertex j:=fun i j=>inside j i
  have cap:k ≤ 9 := by
    by_contra large
    obtain ⟨r,lo,hi,R,start,finish,support⟩:=C45ShortenNine.shorten_nine
      (fun {_ _} e=>e.symm) (fun _ e=>G.irrefl e) minimumDegree margin pLong (by omega) P T lower noP absent
    exact minimal r (by omega) ⟨lo,R,start.trans first,finish.trans last,fun j i=>support i j⟩
  refine ⟨k,lower,?_,T,first,last,noP⟩
  by_contra tooLong
  have nine:k=9:=by omega
  subst k
  let pick:Fin 4 → Fin 10:=fun a=>⟨3*a.val,by have h:=a.isLt;omega⟩
  let CP:Fin 4 → Nat:=fun r=>contacts P (T.vertex (pick r))
  let CQ:Fin 4 → Nat:=fun r=>contacts T (T.vertex (pick r))
  let lifted:=liftOutside P T noP
  let Z:=Exterior P T noP
  let W:Fin 4 → Outside P:=fun r=>⟨T.vertex (pick r),fun i=>noP i _⟩
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts lifted (W r)
  have pBound : (∑ r : Fin 4,CP r)≤p+1 :=
    C45FourContact.selected G P T noP absent (by decide) pLong (by omega)
  let neighbors (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>G.Adj (T.vertex (pick r)) (T.vertex j))
  let allowedBand (r : Fin 4) := Finset.univ.filter (fun j : Fin 10=>Band (3*r.val) j.val ∧ Band j.val (3*r.val))
  have subset (r : Fin 4) : neighbors r⊆allowedBand r := by
    intro j member
    have edge : G.Adj (T.vertex (pick r)) (T.vertex j) := (Finset.mem_filter.mp member).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (c33OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal (pick r) j edge,
      (c33OrdinaryEightFact% Erdos556External.ShortOutsideEight.neighbor_band)
        G T first last inside minimal j (pick r) edge.symm⟩
  have physical (r : Fin 4) : CQ r=(neighbors r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  have qEach (r : Fin 4) : CQ r≤(if r=0 ∨ r=3 then 3 else 2) := by
    have finiteIndices : ∀ r : Fin 4, (allowedBand r).card≤(if r=0 ∨ r=3 then 3 else 2) := by decide +kernel
    exact (physical r).trans_le ((Finset.card_le_card (subset r)).trans (finiteIndices r))
  have split (r:Fin 4):δ ≤ CP r+CQ r+CZ r := by
    have lower:=minimumDegree (T.vertex (pick r))
    have equality:=ShortWindowDetours.two_path_degree_split G P T noP (W r)
    change TwoPathExtension.degree G.Adj (T.vertex (pick r))=CP r+CQ r+CZ r at equality
    omega
  have physicalOrder:Fintype.card V=p+11+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside lifted
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=10+Nat.card Z at second
    omega
  let row (r : Fin 4) (z : Z) : Prop := G.Adj (T.vertex (pick r)) z.val.val
  let S (r : Fin 4) : Finset Z := Finset.univ.filter (row r)
  have edgeAt {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have onlyEnds (a b : Fin 4) (ordered : a.val<b.val) (z : Z)
      (ea : row a z) (eb : row b z) : a=0 ∧ b=3 := by
    have cannot : ¬3*b.val+1≤9+3*a.val := by
      intro room
      have offT : ∀ j,T.vertex j≠z.val.val := by
        intro j same
        exact z.property j (Subtype.ext same)
      obtain ⟨r,_,lo,sh,R,start,finish,support⟩ := PathSegmentSplice.fresh_shortcut T (pick a) (pick b)
        (by dsimp only [pick];omega) (by simpa only [pick] using room) z.val.val offT ea eb.symm
      apply minimal r sh
      refine ⟨lo,R,start.trans first,finish.trans last,?_⟩
      intro t i
      rcases support t with ⟨j,same⟩ | same
      · rw [same];exact noP i j
      · rw [same];exact z.val.property i
    have aa := a.isLt
    have bb := b.isLt
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  have empty {a b : Fin 4} (ordered : a.val<b.val) (notEnds : ¬(a=0 ∧ b=3)) :
      (S a∩S b).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp member
    exact notEnds (onlyEnds a b ordered z (edgeAt ha) (edgeAt hb))
  have counted (r : Fin 4) : CZ r=(S r).card := by
    have carried := ShortWindowDetours.exterior_contacts G P T noP (W r)
    change CZ r=Nat.card {z : Z // row r z} at carried
    exact carried.trans (Nat.card_eq_fintype_card.trans ((fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)))
  have count := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have unionBound : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  have c01 := empty (a := 0) (b := 1) (by decide) (by decide)
  have c02 := empty (a := 0) (b := 2) (by decide) (by decide)
  have c12 := empty (a := 1) (b := 2) (by decide) (by decide)
  have c13 := empty (a := 1) (b := 3) (by decide) (by decide)
  have c23 := empty (a := 2) (b := 3) (by decide) (by decide)
  have h0:=split 0
  have h1:=split 1
  have h2:=split 2
  have h3:=split 3
  have q0:=qEach 0
  have q1:=qEach 1
  have q2:=qEach 2
  have q3:=qEach 3
  rw [(c33OrdinaryEightFact% Erdos556External.ShortOutsideEight.sum_four)] at pBound
  rw [←counted 0,←counted 1,←counted 2,←counted 3] at count
  simp at q0 q1 q2 q3
  have noThree (i j : Fin 10) (far : i.val+3<j.val) (a b : Z) (ab : G.Adj a.val.val b.val.val)
      (enter : G.Adj (T.vertex i) a.val.val) (leave : G.Adj b.val.val (T.vertex j)) : False := by
    have ends : T.vertex i≠T.vertex j := fun equal=>by
      have val := congrArg Fin.val (T.injective equal)
      omega
    have freshA (k : Fin 10) : T.vertex k≠a.val.val :=
      fun equal=>a.property k (Subtype.ext equal)
    have freshB (k : Fin 10) : T.vertex k≠b.val.val :=
      fun equal=>b.property k (Subtype.ext equal)
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [T.vertex i,a.val.val,b.val.val,T.vertex j]
      ⟨by simp [List.nodup_cons,ends,freshA,freshB,G.ne_of_adj ab,
          fun k=>(freshA k).symm,fun k=>(freshB k).symm],
        .cons enter (.cons ab (.cons leave (.single _)))⟩ rfl
    have interior (t : Fin 4) (positive : 0<t.val) (bound : t.val<3) :
        (∀ k,T.vertex k≠R.vertex t) ∧ (∀ k,P.vertex k≠R.vertex t) := by
      have positions : t=1 ∨ t=2 := by omega
      rcases positions with rfl|rfl
      · exact ⟨freshA,a.val.property⟩
      exact ⟨freshB,b.val.property⟩
    obtain ⟨U,starts,ends,support⟩ := PathSegmentSplice.replace_segment T R (by decide) i j
      (by omega) rfl rfl (fun t lo hi=>(interior t lo hi).1)
    apply minimal (9-j.val+i.val+3) (by omega)
    refine ⟨by omega,U,starts.trans first,ends.trans last,?_⟩
    intro t k
    rcases support t with ⟨s,equal⟩|⟨s,positive,bound,equal⟩
    · rw [equal]
      exact noP k s
    rw [equal]
    exact (interior s positive bound).2 k
  let C := S 0∩S 3
  have wFirst (w : Z) (hw : w∈C) : G.Adj (T.vertex 0) w.val.val :=
    edgeAt (Finset.mem_inter.mp hw).1
  have wLast (w : Z) (hw : w∈C) : G.Adj (T.vertex 9) w.val.val :=
    edgeAt (Finset.mem_inter.mp hw).2
  have absentEverywhere (w z : Z) (hw : w∈C) (wz : G.Adj w.val.val z.val.val) (r : Fin 4) : z∉S r := by
    intro present
    have reach := edgeAt present
    have positions : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases positions with rfl|rfl|rfl|rfl
    · exact noThree 0 9 (by decide) z w wz.symm reach (wLast w hw).symm
    · exact noThree 3 9 (by decide) z w wz.symm reach (wLast w hw).symm
    · exact noThree 0 6 (by decide) w z wz (wFirst w hw) reach.symm
    exact noThree 0 9 (by decide) w z wz (wFirst w hw) reach.symm
  have shortcut (u v : V) (start : G.Adj (T.vertex 0) u) (mid : G.Adj u v)
      (stop : G.Adj v (T.vertex 9)) (uLast : u≠T.vertex 9) (firstV : T.vertex 0≠v)
      (freshU : ∀ i,P.vertex i≠u) (freshV : ∀ i,P.vertex i≠v) : False := by
    let route := [T.vertex 0,u,v,T.vertex 9]
    have endsApart : T.vertex 0≠T.vertex 9 :=
      fun eq=>(by decide : (0 : Fin 10)≠9) (T.injective eq)
    have once : route.Nodup := by
      simp [route,List.nodup_cons,G.ne_of_adj start,G.ne_of_adj mid,G.ne_of_adj stop,
        endsApart,uLast,firstV]
    have chain : Erdos556Splices.Chain G.Adj route :=
      .cons start (.cons mid (.cons stop (.single _)))
    let R : Path G.Adj 4 := Erdos556.IndexedPaths.ofList route ⟨once,chain⟩ rfl
    apply minimal 3 (by omega)
    refine ⟨by omega,R,first,last,?_⟩
    intro t i
    have member : R.vertex t∈route := List.getElem_mem _
    simp only [route,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h
    · rw [h];exact noP i 0
    · rw [h];exact freshU i
    · rw [h];exact freshV i
    rw [h];exact noP i 9
  have noTwo (i j : Fin 10) (far : i.val+2<j.val) (extra : 3≤9-j.val+i.val+2)
      (w : Z) (enter : G.Adj (T.vertex i) w.val.val) (leave : G.Adj w.val.val (T.vertex j)) : False := by
    have ends : T.vertex i≠T.vertex j := fun equal=>by
      have val := congrArg Fin.val (T.injective equal)
      omega
    have fresh (k : Fin 10) : T.vertex k≠w.val.val :=
      fun equal=>w.property k (Subtype.ext equal)
    let R : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [T.vertex i,w.val.val,T.vertex j]
      ⟨by simp [List.nodup_cons,ends,fresh,fun k=>(fresh k).symm],
        .cons enter (.cons leave (.single _))⟩ rfl
    have middle (k : Fin 3) (positive : 0<k.val) (inside : k.val<2) : k=1 := Fin.ext (by omega)
    obtain ⟨U,starts,ends,support⟩ := PathSegmentSplice.replace_segment T R (by decide) i j
      (by omega) rfl rfl (by intro k positive inside; rw [middle k positive inside];exact fresh)
    apply minimal (9-j.val+i.val+2) (by omega)
    refine ⟨extra,U,starts.trans first,ends.trans last,?_⟩
    intro t k
    rcases support t with ⟨j,equal⟩|⟨j,pos,inside,equal⟩
    · rw [equal]; exact noP k j
    rw [equal,middle j pos inside]
    exact w.val.property k
  have commonCore (w : Z) (hw : w∈C) : contacts T w.val.val≤2 := by
    let hitsAtCore : Finset (Fin 10) := Finset.univ.filter (fun j=>G.Adj w.val.val (T.vertex j))
    have countCore : contacts T w.val.val=hitsAtCore.card :=
      (fanFact% Erdos556External.TwoPathExtension.filter_card) _
    have noOne : ¬G.Adj w.val.val (T.vertex 1) := by
      intro edge
      exact shortcut (T.vertex 1) w.val.val (T.step 0) edge.symm (wLast w hw).symm
        (fun eq=>(by decide : (1 : Fin 10)≠9) (T.injective eq))
        (fun eq=>w.property 0 (Subtype.ext eq)) (fun i=>noP i 1) w.val.property
    have noEight : ¬G.Adj w.val.val (T.vertex 8) := by
      intro edge
      exact shortcut w.val.val (T.vertex 8) (wFirst w hw) edge (T.step 8)
        (fun eq=>w.property 9 (Subtype.ext eq.symm))
        (fun eq=>(by decide : (0 : Fin 10)≠8) (T.injective eq)) w.val.property (fun i=>noP i 8)
    have sub : hitsAtCore⊆({0,9} : Finset (Fin 10)) := by
      intro i inside
      have hit := (Finset.mem_filter.mp inside).2
      by_cases zero : i=0
      · simp [zero]
      by_cases last : i=9
      · simp [last]
      by_cases one : i=1
      · exact (noOne (one ▸ hit)).elim
      by_cases eight : i=8
      · exact (noEight (eight ▸ hit)).elim
      have valZero : i.val≠0 := fun h=>zero (Fin.ext h)
      have valOne : i.val≠1 := fun h=>one (Fin.ext h)
      have valEight : i.val≠8 := fun h=>eight (Fin.ext h)
      have valLast : i.val≠9 := fun h=>last (Fin.ext h)
      have bound := i.isLt
      by_cases low : i.val=2
      · exact (noTwo i 9 (by omega) (by omega) w hit.symm (wLast w hw).symm).elim
      exact (noTwo 0 i (by omega) (by omega) w (wFirst w hw) hit).elim
    rw [countCore]
    exact (Finset.card_le_card sub).trans (show ({0,9} : Finset (Fin 10)).card≤2 from by decide)
  have chooseNeighbor (w : Z) (hw : w∈C) : ∃ z : Z,G.Adj w.val.val z.val.val := by
    by_contra! empty
    have sparse := BicycleLengthBound.contacts_sparse G P absent w.val.val w.val.property
    have core := commonCore w hw
    have degree := minimumDegree w.val.val
    rw [ShortWindowDetours.two_path_degree_split G P T noP w.val,
      Even47DetourIncidence.exterior_rows G P T noP (fun _=>w.val) 0] at degree
    change δ≤contacts P w.val.val+contacts T w.val.val+
      Fintype.card {z : Z // G.Adj w.val.val z.val.val} at degree
    have zero : Fintype.card {z : Z // G.Adj w.val.val z.val.val}=0 :=
      Fintype.card_eq_zero_iff.mpr ⟨fun z=>empty z.val z.property⟩
    omega
  have shared (w v z : Z) (hw : w∈C) (hv : v∈C) (different : w≠v)
      (wz : G.Adj w.val.val z.val.val) (vz : G.Adj v.val.val z.val.val) : False := by
    have sep (u : Z) (i : Fin 10) : T.vertex i≠u.val.val :=
      fun eq=>u.property i (Subtype.ext eq)
    have dv : w.val.val≠v.val.val := fun eq=>different (Subtype.ext (Subtype.ext eq))
    have ab : T.vertex 0≠T.vertex 9 :=
      fun eq=>(by decide : (0 : Fin 10)≠9) (T.injective eq)
    let path := [T.vertex 0,w.val.val,z.val.val,v.val.val,T.vertex 9]
    have once : path.Nodup := by
      simp [path,List.nodup_cons,sep,ab,dv,G.ne_of_adj wz,G.ne_of_adj vz.symm,
        fun (u : Z) (i : Fin 10)=>Ne.symm (sep u i)]
    have chain : Erdos556Splices.Chain G.Adj path :=
      .cons (wFirst w hw) (.cons wz (.cons vz.symm (.cons (wLast v hv).symm (.single _))))
    let R : Path G.Adj 5 := Erdos556.IndexedPaths.ofList path ⟨once,chain⟩ rfl
    apply minimal 4 (by omega)
    refine ⟨by omega,R,first,last,?_⟩
    intro t i
    have member : R.vertex t∈path := List.getElem_mem _
    simp only [path,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with h|h|h|h|h
    · rw [h];exact noP i 0
    · rw [h];exact w.val.property i
    · rw [h];exact z.val.property i
    · rw [h];exact v.val.property i
    rw [h];exact noP i 9
  let U := ((S 0∪S 1)∪S 2)∪S 3
  let F := (Finset.univ : Finset Z) \ U
  let choose (w : {z : Z // z∈C}) : {z : Z // z∈F} := by
    let z := Classical.choose (chooseNeighbor w.val w.property)
    refine ⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro mem
    have wz := Classical.choose_spec (chooseNeighbor w.val w.property)
    change z∈((S 0∪S 1)∪S 2)∪S 3 at mem
    simp only [Finset.mem_union] at mem
    rcases mem with ((a|b)|c)|d
    · exact absentEverywhere w.val z w.property wz 0 a
    · exact absentEverywhere w.val z w.property wz 1 b
    · exact absentEverywhere w.val z w.property wz 2 c
    exact absentEverywhere w.val z w.property wz 3 d
  have once : Function.Injective choose := by
    intro w v same
    apply Subtype.ext
    by_contra different
    have hit := congrArg Subtype.val same
    have firstLink : G.Adj w.val.val.val (choose w).val.val.val :=
      Classical.choose_spec (chooseNeighbor w.val w.property)
    have lastLink : G.Adj v.val.val.val (choose v).val.val.val :=
      Classical.choose_spec (chooseNeighbor v.val v.property)
    rw [←hit] at lastLink
    exact shared w.val v.val (choose w).val w.property v.property different firstLink lastLink
  have ledger := Fintype.card_le_of_injective choose once
  rw [Fintype.card_of_subtype C (fun _=>Iff.rfl),Fintype.card_of_subtype F (fun _=>Iff.rfl)] at ledger
  have rest : F.card=Fintype.card Z-U.card := by
    dsimp [F]
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
  change U.card≤Fintype.card Z at unionBound
  change CZ 0+CZ 1+CZ 2+CZ 3≤U.card+
    (S 0∩S 1).card+(S 0∩S 2).card+C.card+(S 1∩S 2).card+
    (S 1∩S 3).card+(S 2∩S 3).card at count
  omega

#print axioms shorten_eight

end Erdos556External.C33ShortenEight
end

-- C33CloseDetour
section
namespace Erdos556External.C33CloseDetour

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false
set_option maxHeartbeats 0

theorem close_detour {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+1≤4*δ)
    (stock : 23≤δ) (pLong : 16≤p) (roof : p≤30) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (small : ∀ r : Nat,3≤r → r≤6 → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  classical
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤span := by dsimp only [target];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    C33ShortenEight.shorten_eight G minimum margin stock pLong roof P Q qLong apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases short : length≤6
      · exact small length long short R newApart
      exact longer length (by omega) (by omega) R newApart
    rcases extension with ready | outside
    · exact noStandard ready
    obtain ⟨d,one,two,U,uStart,uEnd,uApart⟩ := outside
    have eligibleLonger : eligible (length+d) :=
      ⟨by omega,U,uStart.trans start,uEnd.trans finish,uApart⟩
    have contradict : length+d≤length := Nat.le_findGreatest (by omega) eligibleLonger
    omega
  apply noStandard
  apply bridge_detour P R newApart i j (by omega) (by dsimp only [target] at within;omega)
    (by dsimp only [target] at nearEnough;omega)
  · rw [start]
    exact enter
  · rw [finish]
    exact leave

#print axioms close_detour
end Erdos556External.C33CloseDetour
end

-- C33Departure
section
namespace Erdos556External.C33Departure

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 0
universe u

theorem route_or_small_components {V : Type u} [Fintype V] {s d links p : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (plan : C33DeparturePlan.PathPlan s d links p)
    (size : Fintype.card V=s-1) (minimum : ∀ v,d-1 ≤ degree G.Adj v)
    (absent : ¬Extends P)
    (connected : ∀ D : Set V,D.ncard < links-1 → (G.induce Dᶜ).Connected) :
    (∃ i j : Fin (p+1),i.val+8 ≤ j.val ∧ j.val ≤ i.val+plan.width ∧
      ∃ q : Nat,3 ≤ q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex 0) ∧ G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) ∨
    (∀ v : Outside P,Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  have available (D : Set V) (h : D.ncard < plan.threshold-1) : (G.induce Dᶜ).Connected :=
    connected D (h.trans_le (Nat.sub_le_sub_right plan.connected 1))
  have positive : 0 < plan.threshold-1 := by have := plan.large;omega
  have room : plan.threshold-1 ≤ p+1 := by have := plan.fits;omega
  rcases plan.ear with ⟨stock,regular⟩|⟨low,roof,hd,hs,ht,hb⟩
  case inr =>
    subst d
    have strong : 18≤links := ht ▸ plan.connected
    rcases C30ExteriorRecruit.recruit G minimum (by decide : 3≤15) P (by omega) absent with
        ⟨D,high⟩|small
    · obtain ⟨S,covers,apart,safe⟩ := C33SecondEar.support G low roof P D high minimum (by omega)
        (fun A few=>connected A (by omega)) absent
      exact Or.inl (C30SafeSupportRoutes.route_from_safe_support G available P S apart safe positive
        (by rw [ht];exact covers) room plan.wide plan.departs)
    exact Or.inr small
  rcases regular with old|new
  · rcases C30ExteriorRecruit.recruit G minimum (show 3 ≤ plan.block by have := plan.blockLarge;omega)
      P plan.margin absent with ⟨B,_⟩|small
    · exact Or.inl (C50ExteriorCyclicRoutes.route_from_block G available P B
        plan.blockLarge positive old room plan.wide plan.departs)
    exact Or.inr small
  exact C30AugmentedBlockRoutes.route_or_small_components G P minimum absent plan.margin
    plan.blockLarge stock positive room plan.wide plan.departs (stock:= (d-1)-(p+2)/2) (by have := plan.stockFit;omega) (size.symm ▸ new) available

#print axioms route_or_small_components
end Erdos556External.C33Departure
end

-- C33OrdinaryAdvance
section
namespace Erdos556External.C33OrdinaryAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 0

macro "c33OrdinaryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort
    `Erdos556External.Even22OrdinaryShort.short14))

def ShortDetours : Prop :=
  ∀ {V : Type} [Fintype V] {p r : Nat} (G : SimpleGraph V) (s : Fin 130),
    65≤s.val → Fintype.card V+1=s.val →
    (∀ v,Odd16Ramp.minimumDegree 16 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd16LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    4*Odd16Ramp.minimumDegree 16 s.val<s.val+17 →
    16≤p → p≤30 → 3≤r → r≤6 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (r+1)),(∀ a b,P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

theorem ordinary (short : ShortDetours) : Odd16CycleMixed.Ordinary := by
  intro V _ G s order later minimum network p P long roof
  classical
  let d := Odd16Ramp.minimumDegree 16 s.val
  have degree := (Odd16DegreeBook.stock s later).1
  have density := (Odd16DegreeBook.stock s later).2
  change 24≤d at degree
  change s.val+8≤4*d at density
  obtain ⟨plan⟩ := C33OrdinaryPathNumbers.ready s later p long roof
  by_contra absent
  rcases C33Departure.route_or_small_components G P plan (by omega) minimum absent network with
    ⟨i,j,gap,near,q,qLong,Q,fresh,enter,leave⟩ | small
  · have longer (r : Nat) (lo : 7≤r) (hi : r+2≤plan.width) (R : Path G.Adj (r+1))
        (apart : ∀ a b,P.vertex a≠R.vertex b) : Extends P ∨ OutsideExtension P R :=
      TeamC32LongDetours.extend G minimum (by omega) P R apart lo (plan.detours r lo hi)
    apply absent
    by_cases rich : s.val+17≤4*d
    · exact Odd36CloseDetour14.close_detour G c33OrdinaryShort% minimum
        (by omega) (by omega) (by omega) qLong P Q fresh longer i j gap near enter leave
    have narrow : 4*Odd16Ramp.minimumDegree 16 s.val<s.val+17 := by omega
    apply C33CloseDetour.close_detour G minimum (by omega) (by omega)
      (by omega) (by omega) qLong P Q fresh _ longer i j gap near enter leave
    intro r low high R apart
    exact short G s later order minimum network narrow long roof low high P R apart
  have ambient : 64≤Fintype.card V := by omega
  rcases BicycleLengthBound.path_length_cases (δ:=d-1) G minimum P absent small with spanning | sparse <;> omega

#print axioms ordinary
end Erdos556External.C33OrdinaryAdvance
end

-- C33OrdinaryShortDetours
section
namespace Erdos556External.C33OrdinaryShortDetours
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 0

private def Budget (s : Nat) : Prop :=
  let d := Odd16Ramp.minimumDegree 16 s
  let m := 4*d-s-3
  let links := Odd16LateRows.links s-1
  s+17≤4*d ∨
    (5≤m ∧ 23≤d-1 ∧ 29≤d-1+m ∧ 52≤2*(d-1)+m ∧ 19≤links+m)

private instance (s : Nat) : Decidable (Budget s) := by
  unfold Budget
  infer_instance

private theorem budget (s : Fin 130) (later : 65≤s.val) : Budget s.val := by
  have rows : ∀ j : Fin 130,65≤j.val → Budget j.val := by decide +kernel
  exact rows s later

theorem short : C33OrdinaryAdvance.ShortDetours := by
  intro V _ p r G s later order minimum network narrow long roof low high P Q apart
  let d := Odd16Ramp.minimumDegree 16 s.val
  let k := Odd16LateRows.links s.val
  let m := 4*d-s.val-3
  have entry := budget s later
  change s.val+17≤4*d ∨
    (5≤m ∧ 23≤d-1 ∧ 29≤d-1+m ∧ 52≤2*(d-1)+m ∧ 19≤k-1+m) at entry
  obtain ⟨floor,stock,credit,heavy,payment⟩ := entry.resolve_left (by omega)
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have cases : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact C33ThreeDetour.extend G minimum margin floor (by omega) payment long (by omega) network P Q apart
  · exact C33FourDetour.extend G minimum margin (by omega) stock credit long (by omega) P Q apart
  · exact C33WeakDetour.extend G (by decide) (by decide) C33Q5Certificates.choose
      minimum margin stock credit heavy long (by omega) P Q apart
  exact C33WeakDetour.extend G (by decide) (by decide) C33Q6Certificates.choose
    minimum margin stock credit heavy long (by omega) P Q apart

#print axioms short
end Erdos556External.C33OrdinaryShortDetours
end
