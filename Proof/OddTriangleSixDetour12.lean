module
public meta import Lean.PrivateName
import all Odd36CrossCharge
import all Erdos556External.Even47DetourIncidence
import all OddDetourWitnessBounds

namespace Erdos556External.OddTriangleSixDetour12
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

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q) (h : Nat) (room : h+3≤6) :
    Nonempty (FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 2) := by
  classical
  let Z := Exterior P Q apart
  let T := liftOutside P Q apart
  let U := firstRows T h room
  let row (r : Fin 4) (z : Z) := G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val
  let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
  let index (r : Fin 4) : Fin 7 := ⟨h+r.val,by have t:=r.isLt;omega⟩
  let F (r : Fin 4) := contacts Q (Q.vertex (index r))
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
    exact consecutive_disjoint G P Q apart noDetour h room r s consecutive z ⟨atRow one,atRow two⟩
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
  have total := four_split G minimum P Q apart U
  unfold fourSum at total
  dsimp only at total
  rw [exterior_rows G P Q apart U 0,exterior_rows G P Q apart U 1,
    exterior_rows G P Q apart U 2,exterior_rows G P Q apart U 3] at total
  change 4*δ≤_+(F 0+F 1+F 2+F 3)+
    (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) at total
  rw [rowCount 0,rowCount 1,rowCount 2,rowCount 3] at total
  let E := T.window (D:=3) ⟨h,by omega⟩
  have pBound : fourSum (fun r=>contacts P (U r).val)≤p+4 := by
    exact (odd75TriangleSixFact% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P E) (fun i j=>(E.vertex j).property i) noStandard
      (fun r=>(U r).val) id (fun _ _ eq=>eq) (fun _=>rfl)
  unfold fourSum at pBound
  dsimp only at pBound
  have size := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at size
  have crossed : (S 0∩S 2).card+(S 1∩S 3).card≤1 := by
    by_cases first : 0<(S 0∩S 2).card
    · have empty : (S 1∩S 3).card=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y yp
        obtain ⟨x,xp⟩ := Finset.card_pos.mp first
        obtain ⟨x0,x2⟩ := Finset.mem_inter.mp xp
        obtain ⟨y1,y3⟩ := Finset.mem_inter.mp yp
        exact Odd36CrossCharge.no_crossed_pair G P Q apart noDetour h room x y
          (atRow x0).symm (atRow x2).symm (atRow y1).symm (atRow y3).symm
      omega
    omega
  have full : 14≤F 0+F 1+F 2+F 3 := by omega
  have firstPair : F 0+F 1≤7 := by
    have paid := pair_bound G triangleFree Q (Q.step ⟨h,by omega⟩)
    simpa [F,index] using paid
  have otherPair : F 2+F 3≤7 := pair_bound G triangleFree Q (Q.step ⟨h+2,by omega⟩)
  have edge03 : G.Adj (Q.vertex (index 0)) (Q.vertex (index 3)) := by
    by_contra missing
    have ea : G.Adj (Q.vertex (index 0)) (Q.vertex (index 1)) := by
      simpa [index] using Q.step ⟨h,by omega⟩
    have eb : G.Adj (Q.vertex (index 1)) (Q.vertex (index 2)) := Q.step ⟨h+1,by omega⟩
    have no02 : ¬G.Adj (Q.vertex (index 2)) (Q.vertex (index 0)) :=
      triangleFree _ _ _ eb ea.symm
    have improved : F 2+F 3≤6 :=
      pair_budget G triangleFree Q (Q.step ⟨h+2,by omega⟩) (index 0) ⟨no02,fun h=>missing h.symm⟩
    omega
  have no03 : (S 0∩S 3).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨one,two⟩ := Finset.mem_inter.mp member
    exact triangleFree _ _ _ edge03 (atRow one) (atRow two)
  omega


private theorem at_most_one_uncovered {Z : Type u} [Fintype Z] {row : Fin 4 → Z → Prop}
    (disjoint : ∀ r s,r≠s → ∀ z,¬(row r z ∧ row s z))
    (dense : Fintype.card Z≤Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
      Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}+1) :
    ∀ z w,(∀ r,¬row r z) → (∀ r,¬row r w) → z=w := by
  classical
  intro z w missZ missW
  by_contra! unequal
  let C := Σ r : Fin 4,{z : Z // row r z}
  let send : C ⊕ Bool → Z := Sum.elim (fun r=>r.2.val) (fun b=>if b then z else w)
  have avoided (b : Bool) (r : Fin 4) : ¬row r (if b then z else w) := by
    cases b
    · exact missW r
    exact missZ r
  have cardC : Fintype.card C=
      Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
        Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z} := by
    simp only [C,Fintype.card_sigma]
    have all : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    simp [all,Nat.add_assoc]
  have once : Function.Injective send := by
    rintro (⟨r,u⟩|b) (⟨s,v⟩|d) same
    · have both : u.val=v.val := same
      by_cases eq : r=s
      · subst s
        have name : u=v := Subtype.ext both
        subst v
        rfl
      exact False.elim (disjoint r s eq u.val ⟨u.property,both.symm ▸ v.property⟩)
    · have eq : u.val=(if d then z else w) := same
      exact False.elim (avoided d r (eq ▸ u.property))
    · have eq : v.val=(if b then z else w) := same.symm
      exact False.elim (avoided b s (eq ▸ v.property))
    cases b <;> cases d <;> simp_all [send,Ne.symm unequal]
  have cap := Fintype.card_le_of_injective send once
  rw [Fintype.card_sum,Fintype.card_bool,cardC] at cap
  omega

theorem four_hits_even {V : Type u} {p : Nat} (G : SimpleGraph V)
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

theorem cover {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+12≤4*δ)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (h : Nat) (room : h+3≤6)
    (fan : FourRowNonconsecutive.Witnesses
      (fun (r : Fin 4) (z : Exterior P Q apart)=>
        G.Adj (firstRows (liftOutside P Q apart) h room r).val z.val.val) 2) :
    let B := gapRows (liftOutside P Q apart) h (by omega) (fan.vertices 0).val (fan.vertices 1).val
    let row (r : Fin 4) (z : Exterior P Q apart) := G.Adj (B r).val z.val.val
    ((4≤contacts Q (fan.vertices 0).val.val) ∨ (4≤contacts Q (fan.vertices 1).val.val)) ∧
      ((contacts Q (fan.vertices 0).val.val<4 ∨ contacts Q (fan.vertices 1).val.val<4) →
        7≤contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) ∧
      (∀ z w,(∀ r,¬row r z) → (∀ r,¬row r w) → z=w) ∧
      (∀ r s,r≠s → ∀ z,¬(row r z ∧ row s z)) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let U := firstRows T h room
  let b := fan.vertices 0
  let c := fan.vertices 1
  let B := gapRows T h (by omega) b.val c.val
  let row (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
  change ((4≤contacts Q b.val.val) ∨ (4≤contacts Q c.val.val)) ∧
    ((contacts Q b.val.val<4 ∨ contacts Q c.val.val<4) →
      7≤contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) ∧
    (∀ z w,(∀ r,¬row r z) → (∀ r,¬row r w) → z=w) ∧
    (∀ r s,r≠s → ∀ z,¬(row r z ∧ row s z))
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
  refine ⟨by omega,?_,at_most_one_uncovered disjoint (by omega),disjoint⟩
  intro small
  change 7≤contacts Q (Q.vertex one)+contacts Q (Q.vertex two)
  rcases small with left|right <;> omega

end Erdos556External.OddTriangleSixDetour12
