module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import all OddDetourWitnessBounds

namespace Erdos556External.OddTriangleSixDetour13
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

macro "odd75TriangleSixFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem pair_budget {V : Type u} {q : Nat} (G : SimpleGraph V)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (Q : Path G.Adj (q+1)) {x y : V} (edge : G.Adj x y)
    (k : Fin (q+1)) (miss : ¬G.Adj x (Q.vertex k) ∧ ¬G.Adj y (Q.vertex k)) :
    contacts Q x+contacts Q y≤q := by
  classical
  let A := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj x (Q.vertex j))
  let B := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj y (Q.vertex j))
  have disjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro j hx hy
    exact triangleFree x y (Q.vertex j) edge (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have above : A∪B ⊆ (Finset.univ : Finset (Fin (q+1))).erase k := by
    intro j hj
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro same
    subst j
    rcases Finset.mem_union.mp hj with hx|hy
    · exact miss.1 (Finset.mem_filter.mp hx).2
    exact miss.2 (Finset.mem_filter.mp hy).2
  have card := Finset.card_le_card above
  rw [Finset.card_union_of_disjoint disjoint,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_fin] at card
  unfold contacts
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact card

private theorem pair_bound {V : Type u} {q : Nat} (G : SimpleGraph V)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (Q : Path G.Adj (q+1)) {x y : V} (edge : G.Adj x y) :
    contacts Q x+contacts Q y≤q+1 := by
  classical
  let A := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj x (Q.vertex j))
  let B := (Finset.univ : Finset (Fin (q+1))).filter (fun j=>G.Adj y (Q.vertex j))
  have disjoint : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro j hx hy
    exact triangleFree x y (Q.vertex j) edge (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have cap : (A∪B).card≤q+1 := by simpa using Finset.card_le_univ (A∪B)
  rw [Finset.card_union_of_disjoint disjoint] at cap
  unfold contacts
  rw [Fintype.card_subtype,Fintype.card_subtype]
  exact cap

private theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>G.Adj (Q.vertex (r.castAdd 3)) z.val.val) 2) := by
  classical
  let Z := Exterior P Q apart
  let T := liftOutside P Q apart
  let U := firstRows T 0 (by decide : 0+3≤6)
  let row (r : Fin 4) (z : Z) := G.Adj (Q.vertex (r.castAdd 3)) z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  let F (r : Fin 4) := contacts Q (Q.vertex (r.castAdd 3))
  change Nonempty (FourRowNonconsecutive.Witnesses row 2)
  by_contra absent
  have atRow {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have overlap (r s : Fin 4) (separate : r.val+1<s.val) : (S r∩S s).card≤1 := by
    by_contra! larger
    let C := {z : Z // z∈S r∩S s}
    have size : Fintype.card C=(S r∩S s).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
    obtain ⟨choice⟩ : Nonempty (Fin 2 ↪ C) :=
      Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,size] using (show 2≤(S r∩S s).card by omega))
    apply absent
    refine ⟨⟨r,s,separate,fun i=>(choice i).val,fun _ _ same=>choice.injective (Subtype.ext same),?_,?_⟩⟩
    · intro i
      exact atRow (Finset.mem_inter.mp (choice i).property).1
    intro i
    exact atRow (Finset.mem_inter.mp (choice i).property).2
  have quiet (r s : Fin 4) (consecutive : r.val+1=s.val) : (S r∩S s).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨one,two⟩ := Finset.mem_inter.mp member
    have cast (i : Fin 4) : (⟨0+i.val,by have h:=i.isLt;omega⟩ : Fin 7)=i.castAdd 3 :=
      Fin.ext (Nat.zero_add _)
    have pairs := consecutive_disjoint G P Q apart noDetour 0 (by decide) r s consecutive z
    rw [cast,cast] at pairs
    exact pairs ⟨atRow one,atRow two⟩
  have cap01 := quiet 0 1 (by decide)
  have cap12 := quiet 1 2 (by decide)
  have cap23 := quiet 2 3 (by decide)
  have cap02 := overlap 0 2 (by decide)
  have cap03 := overlap 0 3 (by decide)
  have cap13 := overlap 1 3 (by decide)
  have ledger := (fanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  have domain : (((S 0∪S 1)∪S 2)∪S 3).card≤Fintype.card Z := Finset.card_le_univ _
  have rowCount (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
    (fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)
  have h := four_split G minimum P Q apart U
  unfold fourSum at h
  dsimp only at h
  rw [exterior_rows G P Q apart U 0,exterior_rows G P Q apart U 1,
    exterior_rows G P Q apart U 2,exterior_rows G P Q apart U 3] at h
  change 4*δ≤_+(F 0+F 1+F 2+F 3)+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at h
  rw [rowCount 0,rowCount 1,rowCount 2,rowCount 3] at h
  let E := T.window (D:=3) ⟨0,by decide⟩
  have pBound : fourSum (fun r=>contacts P (U r).val)≤p+4 := by
    exact (odd75TriangleSixFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) noStandard
      (fun r=>(U r).val) id (fun _ _ eq=>eq) (fun _=>rfl)
  unfold fourSum at pBound
  dsimp only at pBound
  have size := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at size
  have full : 14≤F 0+F 1+F 2+F 3 := by omega
  have firstPair : F 0+F 1≤7 := pair_bound G triangleFree Q (Q.step 0)
  have otherPair : F 2+F 3≤7 := pair_bound G triangleFree Q (Q.step 2)
  have edge03 : G.Adj (Q.vertex 0) (Q.vertex 3) := by
    by_contra missing
    have no02 : ¬G.Adj (Q.vertex 2) (Q.vertex 0) :=
      triangleFree _ _ _ (Q.step 1) (Q.step 0).symm
    have improved : F 2+F 3≤6 :=
      pair_budget G triangleFree Q (Q.step 2) 0 ⟨no02,fun h=>missing h.symm⟩
    omega
  have no03 : (S 0∩S 3).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨one,two⟩ := Finset.mem_inter.mp member
    exact triangleFree _ _ _ edge03 (atRow one) (atRow two)
  omega

private theorem partition_of_rows {Z : Type u} [Fintype Z] {row : Fin 4 → Z → Prop}
    (disjoint : ∀ r s,r≠s → ∀ z,¬(row r z ∧ row s z))
    (dense : Fintype.card Z≤Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) :
    ∀ z,∃ r,row r z := by
  classical
  intro z
  by_contra! miss
  let C := Σ r : Fin 4,{z : Z // row r z}
  let send : C ⊕ Unit → Z := Sum.elim (fun r=>r.2.val) (fun _=>z)
  have cardC : Fintype.card C=
      Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
    simp only [C,Fintype.card_sigma]
    have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    simp [all,Nat.add_assoc]
  have once : Function.Injective send := by
    rintro (⟨r,u⟩|⟨⟩) (⟨s,v⟩|⟨⟩) same
    · have both : u.val=v.val := same
      by_cases eq : r=s
      · subst s
        have name : u=v := Subtype.ext both
        subst v
        rfl
      exact False.elim (disjoint r s eq u.val ⟨u.property,both.symm ▸ v.property⟩)
    · have eq : u.val=z := same
      exact False.elim (miss r (eq ▸ u.property))
    · have eq : v.val=z := same.symm
      exact False.elim (miss s (eq ▸ v.property))
    rfl
  have cap := Fintype.card_le_of_injective send once
  rw [Fintype.card_sum,Fintype.card_unit,cardC] at cap
  omega

private theorem four_hits_even {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart)
    (many : 4≤contacts Q w.val.val) :
    G.Adj w.val.val (Q.vertex 0) ∧ G.Adj w.val.val (Q.vertex 2) ∧
      G.Adj w.val.val (Q.vertex 4) ∧ G.Adj w.val.val (Q.vertex 6) := by
  classical
  let side (r : Fin 7) := if G.Adj w.val.val (Q.vertex r) then 1 else 0
  have sum : contacts Q w.val.val=∑ i,side i := by
    unfold contacts
    rw [Fintype.card_subtype,Finset.card_filter]
  have separated (i j : Fin 7) (step : i.val+1=j.val) : side i+side j≤1 := by
    by_cases first : G.Adj w.val.val (Q.vertex i)
    · have second : ¬G.Adj w.val.val (Q.vertex j) := by
        intro last
        apply ShortWindowDetours.no_lifted_extension P Q apart detour
        exact CommonNeighborExtension.consecutive (edge:=outsideEdge P)
          (fun _ _ e=>e.symm) (liftOutside P Q apart) w.val w.property i j step first last
      simp [side,first,second]
    simp only [side,ite_eq_right first,zero_add]
    split <;> decide
  have stock : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide +kernel
  rw [sum,stock,
    Finset.sum_insert (by decide : (0 : Fin 7)∉({1,2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (1 : Fin 7)∉({2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7)∉({3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (3 : Fin 7)∉({4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (4 : Fin 7)∉({5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7)∉({6} : Finset (Fin 7))),Finset.sum_singleton] at many
  have u (i : Fin 7) : side i≤1 := by unfold side; split <;> decide
  have a := separated 0 1 (by decide)
  have b := separated 1 2 (by decide)
  have c := separated 2 3 (by decide)
  have d := separated 3 4 (by decide)
  have e := separated 4 5 (by decide)
  have f := separated 5 6 (by decide)
  have caps := And.intro (u 0) (And.intro (u 2) (And.intro (u 4) (u 6)))
  obtain ⟨c0,c2,c4,c6⟩ := caps
  have hits : side 0=1 ∧ side 2=1 ∧ side 4=1 ∧ side 6=1 := by omega
  simpa only [side,ite_eq_iff,reduceCtorEq,or_false,and_true,and_false] using hits

private theorem cover {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (h : Nat) (room : h+3≤6)
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 2) :
    let B := gapRows (liftOutside P Q apart) h (by omega) (fan.vertices 0).val (fan.vertices 1).val
    let row (r : Fin 4) (z : Exterior P Q apart) := G.Adj (B r).val z.val.val
    (4≤contacts Q (fan.vertices 0).val.val) ∧ (4≤contacts Q (fan.vertices 1).val.val) ∧
      (∀ z,∃ r,row r z) ∧ (∀ r s,r≠s → ∀ z,¬(row r z ∧ row s z)) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let U := firstRows T h room
  let b := fan.vertices 0
  let c := fan.vertices 1
  let B := gapRows T h (by omega) b.val c.val
  let row (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
  change (4≤contacts Q b.val.val) ∧ (4≤contacts Q c.val.val) ∧
    (∀ z,∃ r,row r z) ∧ (∀ r s,r≠s → ∀ z,¬(row r z ∧ row s z))
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
  have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
  have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
  have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
    (fan.distinct (Subtype.ext same))
  have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
  have bi : outsideEdge P b.val (U fan.first) := (fan.starts 0).symm
  have bj : outsideEdge P b.val (U fan.last) := (fan.ends 0).symm
  have ci : outsideEdge P c.val (U fan.first) := (fan.starts 1).symm
  have cj : outsideEdge P c.val (U fan.last) := (fan.ends 1).symm
  rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
    fan.first fan.last ordered bi bj ci cj with ready | carrier
  · exact False.elim (noLift ready)
  obtain ⟨s,short,S,w,injective,physical⟩ := carrier
  have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+6 := by
    have bound := (odd75TriangleSixFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ (edge : G.Adj _ _)=>edge.symm) P (forgetOutside P S)
      (fun i j=>(S.vertex j).property i) noStandard (fun r=>(B r).val) w injective
      (fun r=>congrArg Subtype.val (physical r))
    omega
  have boundB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
    T noLift b.val b.property
  have boundC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
    T noLift c.val c.property
  change 2*contacts Q b.val.val≤8 at boundB
  change 2*contacts Q c.val.val≤8 at boundC
  let one : Fin 7 := ⟨h+1,by omega⟩
  let two : Fin 7 := ⟨h+2,by omega⟩
  have middle : contacts Q (Q.vertex one)+contacts Q (Q.vertex two)≤7 :=
    pair_bound G triangleFree Q (Q.step ⟨h+1,by omega⟩)
  have lastCount := four_split G minimum P Q apart B
  have order := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at order
  unfold fourSum at lastCount budgetB
  dsimp only at lastCount budgetB
  rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
    exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
  change _≤_+(contacts Q b.val.val+contacts Q c.val.val+
    contacts Q (Q.vertex one)+contacts Q (Q.vertex two))+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at lastCount
  have disjoint (r s : Fin 4) (separate : r≠s) (z : Z) : ¬(row r z ∧ row s z) := by
    intro both
    have notSame : r.val≠s.val := fun eq=>separate (Fin.ext eq)
    by_cases order : r.val<s.val
    · exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
        fan.first fan.last ordered bi bj ci cj r s order z.val z.property both.1 both.2)
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj s r (by omega) z.val z.property both.2 both.1)
  have fourthTotal : Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} ≤ Fintype.card Z := by
    by_contra! more
    obtain ⟨r,s,separate,z,hx,hy⟩ := one_common_neighbour row more
    exact disjoint r s (fun eq=>by subst s;omega) z ⟨hx,hy⟩
  refine ⟨by omega,by omega,partition_of_rows disjoint (by omega),disjoint⟩

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+13≤4*δ)
    (room : p+15≤2*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let Z := Exterior P Q apart
    let T := liftOutside P Q apart
    let U := firstRows T 0 (by decide : 0+3≤6)
    obtain ⟨found⟩ := recruit G minimum margin triangleFree P Q apart noStandard noDetour
    have index (r : Fin 4) : (U r).val=Q.vertex (r.castAdd 3) :=
      congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    have firstFan : FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : Z)=>G.Adj (U r).val z.val.val) 2 := by
      simpa only [index] using found
    let b := firstFan.vertices 0
    let c := firstFan.vertices 1
    obtain ⟨bFull,cFull,coversFirst,onlyFirst⟩ :=
      cover G minimum margin triangleFree P Q apart noStandard noDetour 0 (by decide) firstFan
    have allEven (r : Fin 2) : G.Adj (firstFan.vertices r).val.val (Q.vertex 0) ∧
        G.Adj (firstFan.vertices r).val.val (Q.vertex 2) ∧
          G.Adj (firstFan.vertices r).val.val (Q.vertex 4) ∧
            G.Adj (firstFan.vertices r).val.val (Q.vertex 6) := by
      have either : r=0 ∨ r=1 := by omega
      rcases either with rfl|rfl
      · exact four_hits_even G P Q apart noDetour b bFull
      exact four_hits_even G P Q apart noDetour c cFull
    let later := firstRows T 1 (by decide : 1+3≤6)
    let secondFan : FourRowNonconsecutive.Witnesses
        (fun (r : Fin 4) (z : Z)=>G.Adj (later r).val z.val.val) 2 :=
      ⟨1,3,by decide,firstFan.vertices,firstFan.distinct,
        fun r=>(allEven r).2.1.symm,fun r=>(allEven r).2.2.1.symm⟩
    obtain ⟨_,_,coversSecond,_⟩ :=
      cover G minimum margin triangleFree P Q apart noStandard noDetour 1 (by decide) secondFan
    have transfer (x : Z) (edge : G.Adj (Q.vertex 1) x.val.val) : G.Adj (Q.vertex 3) x.val.val := by
      obtain ⟨r,hit⟩ := coversSecond x
      have choices : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
      rcases choices with rfl|rfl|rfl|rfl
      · exact False.elim (onlyFirst 0 2 (by decide) x ⟨hit,edge⟩)
      · exact False.elim (onlyFirst 1 2 (by decide) x ⟨hit,edge⟩)
      · exact False.elim (onlyFirst 3 2 (by decide) x ⟨hit,edge⟩)
      exact hit
    let middle : Outside P := ⟨Q.vertex 1,fun k=>apart k 1⟩
    have toP := BicycleLengthBound.contacts_sparse G P noStandard (Q.vertex 1) (fun k=>apart k 1)
    have toQ := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q 1
    have split := ShortWindowDetours.two_path_degree_split G P Q apart middle
    have count := ShortWindowDetours.exterior_contacts G P Q apart middle
    change degree G.Adj (Q.vertex 1)=contacts P (Q.vertex 1)+contacts Q (Q.vertex 1)+
      outsideContacts T middle at split
    change outsideContacts T middle=Nat.card {z : Z // G.Adj (Q.vertex 1) z.val.val} at count
    rw [Nat.card_eq_fintype_card] at count
    have stock := minimum (Q.vertex 1)
    have existsX : 0<Fintype.card {z : Z // G.Adj (Q.vertex 1) z.val.val} := by omega
    obtain ⟨x,atOne⟩ := Fintype.card_pos_iff.mp existsX
    have atThree := transfer x atOne
    have b0 := (allEven 0).1
    have b2 := (allEven 0).2.1
    have bNotOne : ¬G.Adj (Q.vertex 1) b.val.val := by
      intro hit
      exact triangleFree _ _ _ (Q.step 0) b0.symm hit
    have bx : b.val.val≠x.val.val := fun eq=>bNotOne (eq.symm ▸ atOne)
    have bFresh (i : Fin 7) : Q.vertex i≠b.val.val :=
      fun same=>b.property i (Subtype.ext same)
    have xFresh (i : Fin 7) : Q.vertex i≠x.val.val :=
      fun same=>x.property i (Subtype.ext same)
    let order : List V := [Q.vertex 0,b.val.val,Q.vertex 2,Q.vertex 1,x.val.val,
      Q.vertex 3,Q.vertex 4,Q.vertex 5,Q.vertex 6]
    have distinct : order.Nodup := by
      have pathOnce (i j : Fin 7) : Q.vertex i=Q.vertex j ↔ i=j :=
        Q.injective.eq_iff
      simp [order,List.nodup_cons,pathOnce,bFresh,xFresh,fun k=>(bFresh k).symm,
        fun k=>(xFresh k).symm,bx]
    have steps : Erdos556Splices.Chain G.Adj order :=
      .cons b0.symm (.cons b2 (.cons (Q.step 1).symm (.cons atOne (.cons atThree.symm
        (.cons (Q.step 3) (.cons (Q.step 4) (.cons (Q.step 5) (.single _))))))))
    let R : Path G.Adj 9 := Erdos556.IndexedPaths.ofList order ⟨distinct,steps⟩ rfl
    apply noDetour
    refine ⟨2,by decide,by decide,R,rfl,rfl,?_⟩
    intro i j
    have present : R.vertex j∈order := List.getElem_mem _
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with same|same|same|same|same|same|same|same|same <;> rw [same]
    · exact apart i 0
    · exact b.val.property i
    · exact apart i 2
    · exact apart i 1
    · exact x.val.property i
    · exact apart i 3
    · exact apart i 4
    · exact apart i 5
    exact apart i 6
  exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.OddTriangleSixDetour13
