module
public meta import Lean.PrivateName
import all Odd36CrossCharge
import all Odd36CliqueContactBudget
import all Erdos556External.Even47DetourIncidence
import all OddFourWindowCharges

/-! Christian Hissibini, private. The equality case of the four-edge
detour at surplus 17, used for the odd ramp starting at m=70. -/
namespace Erdos556External.OddFourDetour14

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u

macro "odd70DetourFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

theorem recruit_two {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ) (long : 12≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (4+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (Q.vertex (i.castAdd 1)) z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A := firstRows T 0 (by decide : 0+3≤4)
  let row (r : Fin 4) (z : Z) := G.Adj (Q.vertex (r.castAdd 1)) z.val.val
  let count (r : Fin 4) := contacts Q (Q.vertex (r.castAdd 1))
  let E := T.window (D:=3) ⟨0,by decide⟩
  have pBound : fourSum (fun r=>contacts P (A r).val)≤p+4 := by
    exact (odd70DetourFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) standard
      (fun r=>(A r).val) id (fun _ _ eq=>eq) (fun _=>rfl)
  have total := four_split G minimum P Q apart A
  unfold fourSum at total pBound
  dsimp only at total pBound
  rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
    exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at total
  let neighbors := Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
    Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}
  change 4*δ≤_+(count 0+count 1+count 2+count 3)+neighbors at total
  have n := split_order G P Q apart
  change Fintype.card V=p+4+2+Fintype.card Z at n
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  have rowCount (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)
  unfold neighbors at total
  rw [rowCount 0,rowCount 1,rowCount 2,rowCount 3] at total
  change Nonempty (FourRowNonconsecutive.Witnesses row 2)
  by_contra absence
  have edgeAt {r : Fin 4} {z : Z} (mem : z∈S r) : row r z := (Finset.mem_filter.mp mem).2
  have cap (r s : Fin 4) (gap : r.val+1<s.val) : (S r∩S s).card≤1 := by
    by_contra! more
    let C := {z : Z // z∈S r∩S s}
    have size : Fintype.card C=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨assign⟩ : Nonempty (Fin 2 ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using (show 2≤(S r∩S s).card by omega))
    exact absence ⟨⟨r,s,gap,fun i=>(assign i).val,fun _ _ eq=>assign.injective (Subtype.ext eq),
      fun i=>edgeAt (Finset.mem_inter.mp (assign i).property).1,
      fun i=>edgeAt (Finset.mem_inter.mp (assign i).property).2⟩⟩
  have empty (r s : Fin 4) (gap : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z mem
    have both := Finset.mem_inter.mp mem
    have pairs := consecutive_disjoint G P Q apart detour 0 (by decide) r s gap z
    have index (i : Fin 4) : (⟨0+i.val,by have t:=i.isLt;omega⟩ : Fin 5)=i.castAdd 1 :=
      Fin.ext (Nat.zero_add _)
    rw [index,index] at pairs
    exact pairs ⟨edgeAt both.1,edgeAt both.2⟩
  have aa := cap 0 2 (by decide)
  have bb := cap 0 3 (by decide)
  have cc := cap 1 3 (by decide)
  have p01 := empty 0 1 (by decide)
  have p12 := empty 1 2 (by decide)
  have p23 := empty 2 3 (by decide)
  have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have domain : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  have ceiling (r : Fin 4) : count r≤4 :=
    contacts_at_vertex_bound (fun _ link=>G.irrefl link) Q (r.castAdd 1)
  have q0 := ceiling 0
  have q1 := ceiling 1
  have q2 := ceiling 2
  have q3 := ceiling 3
  have missing (r : Fin 4) (j : Fin 5) (away : j≠r.castAdd 1)
      (closed : ¬G.Adj (Q.vertex (r.castAdd 1)) (Q.vertex j)) : count r≤3 := by
    let U := (Finset.univ : Finset (Fin 5)).filter (fun k=>G.Adj (Q.vertex (r.castAdd 1)) (Q.vertex k))
    have sub : U⊆((Finset.univ.erase (r.castAdd 1)).erase j) := by
      intro z hz
      have linked := (Finset.mem_filter.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun eq=>closed (eq ▸ linked),
        Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ linked),Finset.mem_univ _⟩⟩
    have upper := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨away,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at upper
    exact ((fanFact% Erdos556External.TwoPathExtension.filter_card) _).trans_le upper
  have missingTwo (r : Fin 4) (j k : Fin 5) (left : j≠r.castAdd 1) (right : k≠r.castAdd 1)
      (different : k≠j) (noj : ¬G.Adj (Q.vertex (r.castAdd 1)) (Q.vertex j))
      (nok : ¬G.Adj (Q.vertex (r.castAdd 1)) (Q.vertex k)) : count r≤2 := by
    let U := (Finset.univ : Finset (Fin 5)).filter (fun k=>G.Adj (Q.vertex (r.castAdd 1)) (Q.vertex k))
    have sub : U⊆(((Finset.univ.erase (r.castAdd 1)).erase j).erase k) := by
      intro z hz
      have linked := (Finset.mem_filter.mp hz).2
      exact Finset.mem_erase.mpr ⟨fun eq=>nok (eq ▸ linked),Finset.mem_erase.mpr ⟨fun eq=>noj (eq ▸ linked),
        Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ linked),Finset.mem_univ _⟩⟩⟩
    have upper := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨different,Finset.mem_erase.mpr ⟨right,Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨left,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at upper
    exact ((fanFact% Erdos556External.TwoPathExtension.filter_card) _).trans_le upper
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have symmetry (a b : Outside P) (link : outsideEdge P a b) : outsideEdge P b a := link.symm
  have noBook (z : Z) (left : row 0 z) (right : row 3 z) :
      ¬G.Adj (Q.vertex 1) (Q.vertex 4) := by
    intro chord
    exact noLift (OddWindowChord.extend_right symmetry T (i:=0) (j:=3)
      (by decide) (by decide) z.val z.property left right.symm chord)
  have noCross :
      ¬(0<(S 0∩S 2).card ∧ 0<(S 1∩S 3).card) := by
    rintro ⟨first,last⟩
    obtain ⟨x,xp⟩ := Finset.card_pos.mp first
    obtain ⟨y,yp⟩ := Finset.card_pos.mp last
    obtain ⟨x0,x2⟩ := Finset.mem_inter.mp xp
    obtain ⟨y1,y3⟩ := Finset.mem_inter.mp yp
    exact Odd36CrossCharge.no_crossed_pair G P Q apart detour 0 (by decide) x y
      (edgeAt x0).symm (edgeAt x2).symm (edgeAt y1).symm (edgeAt y3).symm
  by_cases first : 0<(S 0∩S 2).card
  · have noLast : ¬0<(S 1∩S 3).card := fun last=>noCross ⟨first,last⟩
    obtain ⟨x,xp⟩ := Finset.card_pos.mp first
    obtain ⟨x0,x2⟩ := Finset.mem_inter.mp xp
    have no13 : ¬G.Adj (Q.vertex 1) (Q.vertex 3) := by
      intro chord
      exact noLift (OddWindowChord.extend_right symmetry T (i:=0) (j:=2)
        (by decide) (by decide) x.val x.property (edgeAt x0) (edgeAt x2).symm chord)
    have less1 := missing 1 3 (by decide) no13
    have less3 := missing 3 1 (by decide) (fun link=>no13 link.symm)
    by_cases middle : 0<(S 0∩S 3).card
    · obtain ⟨z,zp⟩ := Finset.card_pos.mp middle
      obtain ⟨z0,z3⟩ := Finset.mem_inter.mp zp
      have less2 := missingTwo 1 3 4 (by decide) (by decide) (by decide) no13
        (noBook z (edgeAt z0) (edgeAt z3))
      omega
    omega
  by_cases last : 0<(S 1∩S 3).card
  · obtain ⟨y,yp⟩ := Finset.card_pos.mp last
    obtain ⟨y1,y3⟩ := Finset.mem_inter.mp yp
    have no02 : ¬G.Adj (Q.vertex 0) (Q.vertex 2) := by
      intro chord
      exact noLift (OddWindowChord.extend_left symmetry T (i:=1) (j:=3)
        (by decide) (by decide) (by decide) y.val y.property (edgeAt y1) (edgeAt y3).symm chord)
    have less0 := missing 0 2 (by decide) no02
    have less2 := missing 2 0 (by decide) (fun link=>no02 link.symm)
    by_cases middle : 0<(S 0∩S 3).card
    · obtain ⟨z,zp⟩ := Finset.card_pos.mp middle
      obtain ⟨z0,z3⟩ := Finset.mem_inter.mp zp
      have less1 := missing 1 4 (by decide) (noBook z (edgeAt z0) (edgeAt z3))
      omega
    omega
  by_cases middle : 0<(S 0∩S 3).card
  · obtain ⟨z,zp⟩ := Finset.card_pos.mp middle
    obtain ⟨z0,z3⟩ := Finset.mem_inter.mp zp
    have less1 := missing 1 4 (by decide) (noBook z (edgeAt z0) (edgeAt z3))
    by_cases chord13 : G.Adj (Q.vertex 1) (Q.vertex 3)
    swap
    · have less3 := missing 3 1 (by decide) (fun link=>chord13 link.symm)
      omega
    by_cases chord24 : G.Adj (Q.vertex 2) (Q.vertex 4)
    swap
    · have less2 := missing 2 4 (by decide) chord24
      omega
    have fresh (i : Fin 5) : Q.vertex i≠z.val.val := fun eq=>z.property i (Subtype.ext eq)
    have qDistinct (i j : Fin 5) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
    let path := [Q.vertex 0,z.val.val,Q.vertex 3,Q.vertex 1,Q.vertex 2,Q.vertex 4]
    have unique : path.Nodup := by
      simp [path,List.nodup_cons,fresh,fun i=>(fresh i).symm,qDistinct]
    have edges : Erdos556Splices.Chain G.Adj path :=
      .cons (edgeAt z0) (.cons (edgeAt z3).symm (.cons chord13.symm
        (.cons (Q.step 1) (.cons chord24 (.single _)))))
    let R : Path G.Adj 6 := Erdos556.IndexedPaths.ofList path ⟨unique,edges⟩ rfl
    apply detour
    refine ⟨1,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have present : R.vertex j∈path := List.getElem_mem _
    simp only [path,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with at0|atz|at3|at1|at2|at4
    · rw [at0]; exact apart i 0
    · rw [atz]; exact z.val.property i
    · rw [at3]; exact apart i 3
    · rw [at1]; exact apart i 1
    · rw [at2]; exact apart i 2
    rw [at4]
    exact apart i 4
  have allFour (r : Fin 4) : count r=4 := by
    have options : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
    rcases options with rfl|rfl|rfl|rfl <;> omega
  have clique (a b : Fin 4) (different : a≠b) :
      G.Adj (Q.vertex (a.castAdd 1)) (Q.vertex (b.castAdd 1)) := by
    by_contra! notAdjacent
    have bNotA : b.castAdd 1≠a.castAdd 1 := fun eq=>different (Fin.ext (congrArg (fun t : Fin 5=>t.val) eq.symm))
    have tooSmall := missing a (b.castAdd 1) bNotA notAdjacent
    have four := allFour a
    omega
  have smaller := Odd36CliqueContactBudget.bound G P (fun r : Fin 4=>Q.vertex (r.castAdd 1))
    (fun i r=>apart i (r.castAdd 1)) clique standard long
  have index (r : Fin 4) : (A r).val=Q.vertex (r.castAdd 1) :=
    congrArg Q.vertex (Fin.ext (Nat.zero_add _))
  have changeCap : fourSum (fun r=>contacts P (A r).val)≤p+3 := by
    simpa only [index] using smaller
  unfold fourSum at changeCap
  dsimp only at changeCap
  omega

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+14≤4*δ) (long : 12≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (4+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 4
    let h := 0
    have room : h+3≤q := by decide
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    let A := firstRows T h room
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨fan⟩ := recruit_two G minimum margin long P Q apart noStandard noDetour
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have physicalA (r : Fin 4) : (A r).val=Q.vertex (r.castAdd 1) := by
      change Q.vertex ⟨h+r.val,by have := r.isLt;omega⟩=Q.vertex (r.castAdd 1)
      exact congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    have bi : outsideEdge P b.val (A fan.first) := by
      change G.Adj b.val.val (A fan.first).val
      rw [physicalA]
      exact (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := by
      change G.Adj b.val.val (A fan.last).val
      rw [physicalA]
      exact (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := by
      change G.Adj c.val.val (A fan.first).val
      rw [physicalA]
      exact (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := by
      change G.Adj c.val.val (A fan.last).val
      rw [physicalA]
      exact (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
      have bound := (odd70DetourFact% Erdos556External.TwoPathExtension.family_budget)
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
    have smaller : contacts Q b.val.val≤2 ∨ contacts Q (Q.vertex one)≤3 := by
      by_contra! dense
      let bits (x : V) (i : Fin 5) := if G.Adj x (Q.vertex i) then 1 else 0
      have totalBits (x : V) : contacts Q x=bits x 0+bits x 1+bits x 2+bits x 3+bits x 4 := by
        unfold contacts
        rw [Fintype.card_subtype,Finset.card_filter]
        have all : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide
        simp [all,bits,Nat.add_assoc]
      have bitBound (x : V) (i : Fin 5) : bits x i≤1 := by
        unfold bits
        split <;> decide
      have notBoth (j k : Fin 5) (next : j.val+1=k.val) : bits b.val.val j+bits b.val.val k≤1 := by
        by_cases first : G.Adj b.val.val (Q.vertex j)
        · have last : ¬G.Adj b.val.val (Q.vertex k) := by
            intro edge
            exact noLift (CommonNeighborExtension.consecutive symmetric T b.val b.property j k next first edge)
          simp [bits,first,last]
        simpa [bits,first] using bitBound b.val.val k
      have e01 := notBoth 0 1 (by decide)
      have e12 := notBoth 1 2 (by decide)
      have e23 := notBoth 2 3 (by decide)
      have e34 := notBoth 3 4 (by decide)
      obtain ⟨stockB,stockOne⟩ := dense
      rw [totalBits] at stockB stockOne
      have bBit0 := bitBound b.val.val 0
      have bBit2 := bitBound b.val.val 2
      have bBit4 := bitBound b.val.val 4
      have hitB0 : bits b.val.val 0=1 := by omega
      have hitB2 : bits b.val.val 2=1 := by omega
      have b0 : G.Adj b.val.val (Q.vertex 0) := by simpa [bits] using hitB0
      have b2 : G.Adj b.val.val (Q.vertex 2) := by simpa [bits] using hitB2
      have oneEq : one=1 := rfl
      rw [oneEq] at stockOne
      have own : bits (Q.vertex 1) 1=0 := by simp [bits]
      have a0 := bitBound (Q.vertex 1) 0
      have a2 := bitBound (Q.vertex 1) 2
      have a3 := bitBound (Q.vertex 1) 3
      have a4 := bitBound (Q.vertex 1) 4
      have hit13 : bits (Q.vertex 1) 3=1 := by omega
      have hit14 : bits (Q.vertex 1) 4=1 := by omega
      have chord13 : G.Adj (Q.vertex 1) (Q.vertex 3) := by simpa [bits] using hit13
      have chord14 : G.Adj (Q.vertex 1) (Q.vertex 4) := by simpa [bits] using hit14
      have fresh (i : Fin 5) : Q.vertex i≠b.val.val := fun eq=>b.property i (Subtype.ext eq)
      have qDistinct (i j : Fin 5) : Q.vertex i=Q.vertex j ↔ i=j := Q.injective.eq_iff
      let path := [Q.vertex 0,b.val.val,Q.vertex 2,Q.vertex 3,Q.vertex 1,Q.vertex 4]
      have unique : path.Nodup := by simp [path,List.nodup_cons,fresh,fun i=>(fresh i).symm,qDistinct]
      have edges : Erdos556Splices.Chain G.Adj path :=
        .cons b0.symm (.cons b2 (.cons (Q.step 2) (.cons chord13.symm (.cons chord14 (.single _)))))
      let R : Path G.Adj 6 := Erdos556.IndexedPaths.ofList path ⟨unique,edges⟩ rfl
      apply noDetour
      refine ⟨1,by decide,by decide,R,rfl,rfl,?_⟩
      intro i j
      have present : R.vertex j∈path := List.getElem_mem _
      simp only [path,List.mem_cons,List.not_mem_nil,or_false] at present
      rcases present with at0|atb|at2|at3|at1|at4
      · rw [at0]; exact apart i 0
      · rw [atb]; exact b.val.property i
      · rw [at2]; exact apart i 2
      · rw [at3]; exact apart i 3
      · rw [at1]; exact apart i 1
      rw [at4]
      exact apart i 4
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤3*q+1 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤3*q+1
      rcases smaller with nb|nc <;> omega
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    dsimp only [q,h] at budgetB qBoundB order lastCount
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.OddFourDetour14
