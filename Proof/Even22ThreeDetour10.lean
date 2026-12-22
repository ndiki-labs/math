module
public meta import Lean.PrivateName
import all Even22ThreeDetourSplit10
import all Even22ThreeFanExecute
import all Odd34FanWitness

namespace Erdos556External.Even22ThreeDetour10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd31ThreeFanData
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6000000
universe u

macro "odd70ThreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem fan_links {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4)
    (x : V) (i j : Fin 4) (different : i≠j)
    (xi : G.Adj (Q.vertex i) x) (xj : G.Adj (Q.vertex j) x)
    (cap : contacts Q x≤2) (r : Fin 4) :
    (r=i ∨ r=j) ↔ G.Adj (Q.vertex r) x := by
  classical
  constructor
  · rintro (rfl|rfl)
    · exact xi
    exact xj
  intro hit
  by_contra neither
  let S := (Finset.univ : Finset (Fin 4)).filter (fun k=>G.Adj x (Q.vertex k))
  have included : ({i,j,r} : Finset (Fin 4)) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hk with rfl|rfl|rfl
    · exact xi.symm
    · exact xj.symm
    exact hit.symm
  have size : ({i,j,r} : Finset (Fin 4)).card=3 := by
    have ri : r≠i := fun link=>neither (Or.inl link)
    have rj : r≠j := fun link=>neither (Or.inr link)
    simp [Finset.card_insert_of_notMem,different,ri.symm,rj.symm]
  have comparison := Finset.card_le_card included
  rw [size] at comparison
  have eq : contacts Q x=S.card := (fanFact% Erdos556External.TwoPathExtension.filter_card) _
  omega

macro "fullRows%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22ThreeDetourSplit10
    `Erdos556External.Even22ThreeDetourSplit10.full_of_three))

private theorem guarded_edges {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b c : Exterior P Q apart) (mode : Fin 3)
    (bLinks : ∀ r : Fin 4,(r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
      G.Adj (Q.vertex r) b.val.val)
    (cLinks : ∀ r : Fin 4,(r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
      G.Adj (Q.vertex r) c.val.val)
    (a d e f : Bool)
    (aLink : a=true ↔ G.Adj (Q.vertex 0) (Q.vertex 2))
    (dLink : d=true ↔ G.Adj (Q.vertex 1) (Q.vertex 3))
    (eLink : e=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3))
    (fLink : f=true ↔ G.Adj b.val.val c.val.val) :
    ∀ i j,link (routeEdges mode a d e f) i j ↔ G.Adj (labels b c i) (labels b c j) := by
  classical
  have conditional (flag : Bool) (t y : Tag×Tag) :
      t∈(if flag then [y] else []) ↔ flag=true ∧ t=y := by
    cases flag <;> simp
  have s01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have s12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have s23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have modes : mode=0 ∨ mode=1 ∨ mode=2 := by omega
  intro i j
  have sym (x y : V) : G.Adj x y ↔ G.Adj y x := G.adj_comm _ _
  have l0 : labels b c 0=Q.vertex 0 := rfl
  have l1 : labels b c 1=Q.vertex 1 := rfl
  have l2 : labels b c 2=Q.vertex 2 := rfl
  have l3 : labels b c 3=Q.vertex 3 := rfl
  have l4 : labels b c 4=b.val.val := rfl
  have l5 : labels b c 5=c.val.val := rfl
  have tags (k : Tag) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by fin_cases k <;> decide
  have bReverse (r : Fin 4) : G.Adj b.val.val (Q.vertex r) ↔
      (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) :=
    (sym _ _).trans (bLinks r).symm
  have cReverse (r : Fin 4) : G.Adj c.val.val (Q.vertex r) ↔
      (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) :=
    (sym _ _).trans (cLinks r).symm
  have aRev : G.Adj (Q.vertex 2) (Q.vertex 0) ↔ a=true := (sym _ _).trans aLink.symm
  have dRev : G.Adj (Q.vertex 3) (Q.vertex 1) ↔ d=true := (sym _ _).trans dLink.symm
  have eRev : G.Adj (Q.vertex 3) (Q.vertex 0) ↔ e=true := (sym _ _).trans eLink.symm
  have fRev : G.Adj c.val.val b.val.val ↔ f=true := (sym _ _).trans fLink.symm
  rcases modes with rfl|rfl|rfl <;>
    rcases tags i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases tags j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [link,routeEdges,conditional,l0,l1,l2,l3,l4,l5,ends,G.irrefl,
      s01,s01.symm,s12,s12.symm,s23,s23.symm,←aLink,←dLink,←eLink,←fLink,
      ←bLinks,←cLinks,bReverse,cReverse,aRev,dRev,eRev,fRev]
  all_goals
    have coreOne : Fin.ofNat 4 1=1 := by decide
    have castOne : Fin.castAdd 2 (Fin.ofNat 4 1)=(1 : Fin 6) := by decide
    try first | decide | (simp [coreOne,castOne,show Fin.castAdd 2 (1 : Fin 4) = (1 : Fin 6) by rfl])
  all_goals by_cases flag : f=true <;> simp [flag] <;> decide

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (stock : 35≤δ) (long : 10≤p) (roof : p≤41)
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
    have index (i : Fin 4) : (A i).val=Q.vertex i := congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    obtain ⟨found⟩ := Even22ThreeDetourSplit10.split G minimum margin long stock roof P Q apart noStandard noDetour
    have double : Nonempty (FourRowNonconsecutive.Witnesses (fun i (z : Z)=>G.Adj (A i).val z.val.val) 2) :=
      ⟨⟨found.first,found.last,found.gap,found.vertices,found.distinct,
        fun j=>by simpa only [index] using found.starts j,
        fun j=>by simpa only [index] using found.ends j⟩⟩
    have order := split_order G P Q apart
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
      have bound := Odd35LocalAccounting.pathBudget G P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard w injective
      have rows (r : Fin 4) : (forgetOutside P S).vertex (w r)=(B r).val :=
        congrArg Subtype.val (physical r)
      have enumeration : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
      rw [enumeration] at bound
      simp [rows] at bound
      unfold fourSum
      dsimp only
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

    have center : 3≤contacts Q (Q.vertex one) ∨ 3≤contacts Q (Q.vertex two) := by omega
    have chords : G.Adj (Q.vertex 0) (Q.vertex 2) ∨ G.Adj (Q.vertex 1) (Q.vertex 3) := by
      rcases center with lc|rc
      · right
        exact fullRows% G Q (by decide : (1 : Fin 4)≠3) lc
      left
      exact (fullRows% G Q (by decide : (2 : Fin 4)≠0) rc).symm
    have separation : fan.first≠fan.last := fun same=>by have gap := fan.gap; rw [same] at gap; omega
    have inRange : h ≤ fan.first.val ∧ fan.first.val+1<fan.last.val ∧ fan.last.val≤h+3 := by
      have gap := fan.gap
      have high := fan.last.isLt
      dsimp [h]
      omega
    obtain ⟨mode,first,last⟩ := Odd35LowWitness.classify_ends room fan.first fan.last inRange
    have first' : (ends (q:=3) 0 mode).1=fan.first := first
    have last' : (ends (q:=3) 0 mode).2=fan.last := last
    have bLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) b.val.val := by
      rw [first',last']
      exact fan_links G Q _ _ _ separation (by simpa only [index] using bi.symm)
        (by simpa only [index] using bj.symm) (by omega) r
    have cLinks (r : Fin 4) : (r=(ends (q:=3) 0 mode).1 ∨ r=(ends (q:=3) 0 mode).2) ↔
        G.Adj (Q.vertex r) c.val.val := by
      rw [first',last']
      exact fan_links G Q _ _ _ separation (by simpa only [index] using ci.symm)
        (by simpa only [index] using cj.symm) (by omega) r
    let a := decide (G.Adj (Q.vertex 0) (Q.vertex 2))
    let d := decide (G.Adj (Q.vertex 1) (Q.vertex 3))
    let e := decide (G.Adj (Q.vertex 0) (Q.vertex 3))
    let f := decide (G.Adj b.val.val c.val.val)
    have aLink : a=true ↔ G.Adj (Q.vertex 0) (Q.vertex 2) := Iff.of_eq decide_eq_true_eq
    have dLink : d=true ↔ G.Adj (Q.vertex 1) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have eLink : e=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3) := Iff.of_eq decide_eq_true_eq
    have fLink : f=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
    have result := choose mode a d e f (chords.imp aLink.mpr dLink.mpr)
    exact Even22ThreeFanExecute.exclude G minimum margin stock P Q apart noStandard noDetour b c
      (fun same=>distinct (congrArg Subtype.val same)) _
      (guarded_edges G P Q apart b c mode bLinks cLinks a d e f aLink dLink eLink fLink) result
  · exact Or.inl (Classical.byContradiction noStandard)

#print axioms extend
end Erdos556External.Even22ThreeDetour10
