module
public meta import Lean.PrivateName
import all Odd36CrossCharge
import all OddWindowChord
import all Odd33NearCliqueBudget
import all Odd34TriangleFour10
import all Odd34TriangleOrder10
import all Odd35TriangleSmallBudget11
import all Erdos556External.Even47DetourIncidence

/-! Christian Hissibini, private. Three-edge detours at surplus 17. -/
namespace Erdos556External.Odd33ThreeDetour11

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u

macro "odd70ThreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "wholeRows%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd35TriangleSmallBudget11
    `Erdos556External.Odd35TriangleSmallBudget11.partition_of_rows))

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

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ) (long : 10≤p) (stock : p+13≤2*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (3+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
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
          16≤pLimit+qLimit+extLimit := by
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
        omega
      have index (i : Fin 4) : (A i).val=Q.vertex i :=
        congrArg Q.vertex (Fin.ext (Nat.zero_add _))
      have richer := allRows
      simp only [index] at richer
      obtain ⟨u,v,uv,edges⟩ := almost_complete G Q richer
      have shorterBudget : fourSum (fun r=>contacts P (A r).val)≤p+2 := by
        have improved := Odd33NearCliqueBudget.bound G P Q.vertex Q.injective apart u v uv edges noStandard long
        simpa only [index] using improved
      have full : 12≤fourSum (fun r=>contacts Q (Q.vertex r)) := by
        have lower := charge 2 _ 2 shorterBudget (le_refl _) externalCap
        simpa only [index] using (show 12≤fourSum (fun r=>contacts Q (A r).val) by omega)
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
      have many : Fintype.card Z+2≤Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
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
      omega
    obtain ⟨fan⟩ := double
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (odd70ThreeFact% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ (edge : G.Adj _ _)=>edge.symm) P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard (fun r=>(B r).val) w injective
        (fun r=>congrArg Subtype.val (physical r))
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤q+2 at sparseB
    change 2*contacts Q c.val.val≤q+2 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have disjoint (r s : Fin 4) (ne : r≠s) (z : Z) : ¬(rowB r z ∧ rowB s z) := by
      intro both
      have vals : r.val≠s.val := fun eq=>ne (Fin.ext eq)
      by_cases before : r.val<s.val
      · exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
          fan.first fan.last ordered bi bj ci cj r s before z.val z.property both.1 both.2)
      exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
        fan.first fan.last ordered bi bj ci cj s r (by omega) z.val z.property both.2 both.1)
    let extSum := Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}
    have extCap : extSum≤Fintype.card Z := by
      by_contra! excess
      obtain ⟨i,j,ne,z,first,last⟩ := one_common_neighbour rowB excess
      exact disjoint i j (fun eq=>by subst j;omega) z ⟨first,last⟩
    have lastCount := four_split G minimum P Q apart B
    unfold fourSum at lastCount budgetB
    dsimp only at lastCount budgetB
    rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
      exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
    change 4*δ≤_+(contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex one)+contacts Q (Q.vertex two))+extSum at lastCount
    change Fintype.card V=p+3+2+Fintype.card Z at order
    change 2*contacts Q b.val.val≤5 at sparseB
    change 2*contacts Q c.val.val≤5 at sparseC
    change contacts Q (Q.vertex one)≤3 at c1
    change contacts Q (Q.vertex two)≤3 at c2
    have center1 : 3≤contacts Q (Q.vertex one) := by omega
    have center2 : 3≤contacts Q (Q.vertex two) := by omega
    have whole := wholeRows% disjoint (by omega : Fintype.card Z≤extSum)
    have e13 : G.Adj (Q.vertex 1) (Q.vertex 3) := full_of_three G Q (by decide) center1
    have e02 : G.Adj (Q.vertex 0) (Q.vertex 2) := (full_of_three G Q (by decide : (2 : Fin 4)≠0) center2).symm
    have fanChoice : fan.first=0 ∧ fan.last=3 := by
      have gap := fan.gap
      rcases (show (fan.first=0 ∧ fan.last=2) ∨ (fan.first=0 ∧ fan.last=3) ∨
          (fan.first=1 ∧ fan.last=3) by omega) with ⟨eq0,eq2⟩|middle|⟨eq1,eq3⟩
      · rw [eq0] at bi
        rw [eq2] at bj
        exact False.elim (noLift (OddWindowChord.extend_right symmetric T (i:=0) (j:=2)
          (by decide) (by decide) b.val b.property bi.symm bj e13))
      · exact middle
      rw [eq1] at bi
      rw [eq3] at bj
      exact False.elim (noLift (OddWindowChord.extend_left symmetric T (i:=1) (j:=3)
        (by decide) (by decide) (by decide) b.val b.property bi.symm bj e02))
    rw [fanChoice.1] at bi ci
    rw [fanChoice.2] at bj cj
    have noCenter1 (y : Z) (y0 : G.Adj y.val.val (Q.vertex 0)) :
        ¬G.Adj y.val.val (Q.vertex 1) := by
      intro hit
      exact noLift (CommonNeighborExtension.consecutive symmetric T y.val y.property 0 1 (by decide) y0 hit)
    have noCenter2 (y : Z) (y3 : G.Adj y.val.val (Q.vertex 3)) :
        ¬G.Adj y.val.val (Q.vertex 2) := by
      intro hit
      exact noLift (CommonNeighborExtension.consecutive symmetric T y.val y.property 2 3 (by decide) hit y3)
    have bothFans : G.Adj b.val.val c.val.val := by
      obtain ⟨r,hit⟩ := whole b
      have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases options with rfl|rfl|rfl|rfl
      · exact False.elim (G.irrefl hit)
      · exact hit.symm
      · exact False.elim (noCenter1 b bi hit.symm)
      exact False.elim (noCenter2 b bj hit.symm)
    let raw : Finset Z := Finset.univ.filter (fun x=>G.Adj (Q.vertex 0) x.val.val)
    let available := (raw.erase b).erase c
    have size := Odd34TriangleFour10.outside_count G minimum P Q apart noStandard 0 raw
      (fun z=>by simp [raw])
    have eraseBound (U : Finset Z) (y : Z) : U.card≤(U.erase y).card+1 := by
      by_cases member : y∈U
      · rw [Finset.card_erase_of_mem member]
        omega
      rw [Finset.erase_eq_of_notMem member]
      omega
    have firstErase := eraseBound raw b
    have secondErase := eraseBound (raw.erase b) c
    change 2*δ≤p+2+2*3+2*raw.card at size
    have many : 0<available.card := by
      change raw.card≤(raw.erase b).card+1 at firstErase
      change (raw.erase b).card≤available.card+1 at secondErase
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp many
    obtain ⟨xc,rest⟩ := Finset.mem_erase.mp hx
    obtain ⟨xb,xRaw⟩ := Finset.mem_erase.mp rest
    have x0 := (Finset.mem_filter.mp xRaw).2
    obtain ⟨r,hit⟩ := whole x
    let extra (i : Fin 3) : Z := if i=0 then b else if i=1 then c else x
    have distinct' : b≠c := fun eq=>distinct (congrArg Subtype.val eq)
    have once : Function.Injective extra := by
      intro i j eq
      have options (k : Fin 3) : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases options i with rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl <;>
        simp_all [extra,Ne.symm distinct',Ne.symm xb,Ne.symm xc]
    apply noDetour
    have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases options with rfl|rfl|rfl|rfl
    · let order : Fin 5→Fin 7 := fun i=>[0,6,4,5,3][i.val]
      apply Odd34TriangleOrder10.realize P Q apart extra once (d:=1) (by decide) (by decide) order
        (by decide) rfl rfl
      intro i
      fin_cases i
      · exact x0
      · exact hit.symm
      · exact bothFans
      exact cj
    · let order : Fin 5→Fin 7 := fun i=>[0,6,5,4,3][i.val]
      apply Odd34TriangleOrder10.realize P Q apart extra once (d:=1) (by decide) (by decide) order
        (by decide) rfl rfl
      intro i
      fin_cases i
      · exact x0
      · exact hit.symm
      · exact bothFans.symm
      exact bj
    · let order : Fin 5→Fin 7 := fun i=>[0,6,1,2,3][i.val]
      apply Odd34TriangleOrder10.realize P Q apart extra once (d:=1) (by decide) (by decide) order
        (by decide) rfl rfl
      intro i
      fin_cases i
      · exact x0
      · exact hit.symm
      · exact Q.step 1
      exact Q.step 2
    let order : Fin 5→Fin 7 := fun i=>[0,6,2,1,3][i.val]
    apply Odd34TriangleOrder10.realize P Q apart extra once (d:=1) (by decide) (by decide) order
      (by decide) rfl rfl
    intro i
    fin_cases i
    · exact x0
    · exact hit.symm
    · exact (Q.step 1).symm
    exact e13
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.Odd33ThreeDetour11
