module
public meta import Lean.PrivateName
import all Odd36CrossCharge
import all OddWindowChord
import all Odd33NearCliqueBudget
import all Odd27Strong13ThreeNoFans
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. Three-edge detours at margin ten. -/
namespace Erdos556External.Odd27Strong13ThreeDetourSplit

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

theorem split {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ) (long : 14≤p) (stock : 34≤δ) (roof : p≤52)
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
          15≤pLimit+qLimit+extLimit := by
        unfold fourSum at counted paidP paidQ
        dsimp only at counted paidP paidQ
        rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
          exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
        change 4*δ≤_+_+(Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
          Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at counted
        change Fintype.card V=p+3+2+Fintype.card Z at order
        omega
      have allRows : 10≤fourSum (fun r=>contacts Q (A r).val) := by
        have lower := charge 4 _ 2 pBound (le_refl _) externalCap
        have parity := chord_count G Q
        have idx (i : Fin 4) : (A i).val=Q.vertex i :=
          congrArg Q.vertex (Fin.ext (Nat.zero_add _))
        simp only [←idx] at parity
        omega
      have index (i : Fin 4) : (A i).val=Q.vertex i :=
        congrArg Q.vertex (Fin.ext (Nat.zero_add _))
      have richer := allRows
      simp only [index] at richer
      obtain ⟨u,v,uv,edges⟩ := almost_complete G Q richer
      have shorterBudget : fourSum (fun r=>contacts P (A r).val)≤p+2 := by
        have improved := Odd33NearCliqueBudget.bound G P Q.vertex Q.injective apart u v uv edges noStandard (by omega)
        simpa only [index] using improved
      have full : 12≤fourSum (fun r=>contacts Q (Q.vertex r)) := by
        have lower := charge 2 _ 2 shorterBudget (le_refl _) externalCap
        have parity := chord_count G Q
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
      exact Odd27Strong13ThreeNoFans.impossible G minimum margin stock roof P Q apart noStandard noDetour
        clique w (((physical 0 w).mp (hit (Finset.mem_inter.mp hw).1)).symm)
        (((physical 3 w).mp (hit (Finset.mem_inter.mp hw).2)).symm) covered eachSmall
    obtain ⟨good⟩ := double
    have pos (i : Fin 4) : (A i).val=Q.vertex i := congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    exact ⟨⟨good.first,good.last,good.gap,good.vertices,good.distinct,
      fun j=>by simpa only [row,pos] using good.starts j,
      fun j=>by simpa only [row,pos] using good.ends j⟩⟩

#print axioms split
end Erdos556External.Odd27Strong13ThreeDetourSplit
