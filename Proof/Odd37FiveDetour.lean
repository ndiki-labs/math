module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import all Odd39FiveDetour
import all Odd37FiveFanOrders
import all OddFourWindowCharges

/-! Private Erdős #556 collaboration under Christian Hissibini.
The ordinary five-edge exterior detour with surplus fifteen. -/
namespace Erdos556External.Odd37FiveDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd37FiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "fivePrior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour name.getId))

private theorem close_dense {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (h : Nat) (room : h+3 ≤ 5) (i j : Fin 6) (low : h ≤ i.val)
    (separated : i.val+2 ≤ j.val) (high : j.val ≤ h+3)
    (w : Exterior P Q apart) (left : G.Adj (Q.vertex i) w.val.val)
    (right : G.Adj (Q.vertex j) w.val.val) (three : 3 ≤ contacts Q w.val.val)
    (one two : Fin 6) (onePos : one.val=h+1) (twoPos : two.val=h+2)
    (oneFull : contacts Q (Q.vertex one)=5) (twoFull : contacts Q (Q.vertex two)=5) :
    OutsideExtension P Q := by
  classical
  have third : ∃ k : Fin 6,k ≠ i ∧ k ≠ j ∧ G.Adj w.val.val (Q.vertex k) := by
    by_contra! none
    let members := (Finset.univ : Finset (Fin 6)).filter (fun k=>G.Adj w.val.val (Q.vertex k))
    have subset : members⊆({i,j} : Finset (Fin 6)) := by
      intro k hit
      by_cases eq : k=i
      · simp [eq]
      by_cases same : k=j
      · simp [same]
      exact False.elim (none k eq same (Finset.mem_filter.mp hit).2)
    have size : members.card=contacts Q w.val.val := (Fintype.card_subtype _).symm
    have cap := Finset.card_le_card subset
    have distinct : i ≠ j := by
      intro same
      have eq := congrArg Fin.val same
      omega
    rw [size,Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using distinct),
      Finset.card_singleton] at cap
    omega
  obtain ⟨k,ki,kj,kw⟩ := third
  obtain ⟨f,inj,first,last,each⟩ := Odd37FiveFanOrders.choose h i j k room low separated high ki kj
  let tag (a : Fin 7) : Option (Fin 6) := if hs : a.val<6 then some ⟨a.val,hs⟩ else none
  have keep (a : Fin 7) (hs : a.val<6) : tag a=some ⟨a.val,hs⟩ := dif_pos hs
  have put (a : Fin 7) (hs : ¬a.val<6) : tag a=none := dif_neg hs
  have injective : Function.Injective tag := by
    intro a b same
    by_cases ha : a.val<6 <;> by_cases hb : b.val<6
    · rw [keep a ha,keep b hb] at same
      exact Fin.ext (congrArg (fun x : Fin 6=>x.val) (Option.some.inj same))
    · rw [keep a ha,put b hb] at same
      contradiction
    · rw [put a ha,keep b hb] at same
      contradiction
    apply Fin.ext
    have ta := a.isLt
    have tb := b.isLt
    omega
  have full (u v : Fin 6) (distinct : u ≠ v) (five : contacts Q (Q.vertex u)=5) :
      G.Adj (Q.vertex u) (Q.vertex v) := by
    by_contra absent
    have lim := (fivePrior% Erdos556External.Odd39FiveDetour.contact_missing_bound) G Q u v distinct absent
    omega
  have along (u v : Fin 6) (adjacent : u.val+1=v.val) : G.Adj (Q.vertex u) (Q.vertex v) := by
    let a : Fin 5 := ⟨u.val,by have := v.isLt;omega⟩
    have e0 : a.castSucc=u := Fin.ext rfl
    have e1 : a.succ=v := Fin.ext adjacent
    exact e0 ▸ e1 ▸ Q.step a
  have hit (v : Fin 6) (use : v.val=i.val ∨ v.val=j.val ∨ v.val=k.val) :
      G.Adj (Q.vertex v) w.val.val := by
    rcases use with eq|eq|eq
    · exact (Fin.ext eq).symm ▸ left
    · exact (Fin.ext eq).symm ▸ right
    exact (Fin.ext eq).symm ▸ kw.symm
  have edge (a b : Fin 7) (visit : Odd37FiveFanOrders.allowed h i j k a b) :
      G.Adj ((tag a).elim w.val.val Q.vertex) ((tag b).elim w.val.val Q.vertex) := by
    by_cases ha : a.val<6 <;> by_cases hb : b.val<6
    · have sa : a.val ≠ 6 := by omega
      have sb : b.val ≠ 6 := by omega
      simp only [Odd37FiveFanOrders.allowed,if_neg sa,if_neg sb] at visit
      rw [keep a ha,keep b hb]
      let u : Fin 6 := ⟨a.val,ha⟩
      let v : Fin 6 := ⟨b.val,hb⟩
      have diff : u ≠ v := fun e=>visit.1 (Fin.ext (congrArg (fun x : Fin 6=>x.val) e))
      rcases visit.2 with before|after|uOne|uTwo|vOne|vTwo
      · exact along u v before
      · exact (along v u after).symm
      · exact full u v diff (by rw [show u=one from Fin.ext (uOne.trans onePos.symm)]; exact oneFull)
      · exact full u v diff (by rw [show u=two from Fin.ext (uTwo.trans twoPos.symm)]; exact twoFull)
      · exact (full v u diff.symm (by rw [show v=one from Fin.ext (vOne.trans onePos.symm)]; exact oneFull)).symm
      exact (full v u diff.symm (by rw [show v=two from Fin.ext (vTwo.trans twoPos.symm)]; exact twoFull)).symm
    · have sa : a.val ≠ 6 := by omega
      have sb : b.val=6 := by have := b.isLt;omega
      simp only [Odd37FiveFanOrders.allowed,if_neg sa,if_pos sb] at visit
      rw [keep a ha,put b hb]
      exact hit ⟨a.val,ha⟩ visit
    · have sa : a.val=6 := by have := a.isLt;omega
      simp only [Odd37FiveFanOrders.allowed,if_pos sa] at visit
      rw [put a ha,keep b hb]
      exact (hit ⟨b.val,hb⟩ visit).symm
    rw [put a ha,put b hb]
    have sa : a.val=6 := by have := a.isLt;omega
    have sb : b.val=6 := by have := b.isLt;omega
    have flags := i.isLt
    have others := j.isLt
    have final := k.isLt
    simp only [Odd37FiveFanOrders.allowed,if_pos sa,sb] at visit
    omega
  apply (fivePrior% Erdos556External.Odd39FiveDetour.outside_detour_from_order) G P Q apart w
    (tag ∘ f) (injective.comp inj)
  · change tag (f 0)=some 0
    rw [first]
    rfl
  · change tag (f 6)=some 5
    rw [last]
    rfl
  intro t
  exact edge _ _ (each t)

set_option maxHeartbeats 2500000 in
private theorem recruit_window {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ) (long : 12≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤5,Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A (h : Nat) (room : h+3≤5) := firstRows T h room
  let row (h : Nat) (room : h+3≤5) (r : Fin 4) (z : Z) := G.Adj (A h room r).val z.val.val
  let count (h : Nat) (room : h+3≤5) (r : Fin 4) := Fintype.card {z // row h room r z}
  let score (h : Nat) (room : h+3≤5) := fourSum (count h room)
  let u (i : Fin 6) := contacts P (Q.vertex i)
  let v (i : Fin 6) := contacts Q (Q.vertex i)
  have room0 : 0+3≤5 := by decide
  have room2 : 2+3≤5 := by decide
  by_contra! noFan
  have exposure (h : Nat) (room : h+3 ≤ 5) :
      fourSum (fun i=>contacts Q (A h room i).val)+score h room≤Fintype.card Z+20 := by
    apply Nat.le_of_not_gt
    intro large
    have sufficient : Fintype.card Z+4*5+3*(2-1) <
        fourSum (fun i=>contacts Q (A h room i).val)+score h room+3 := by omega
    apply (noFan h room).false
    exact Classical.choice (OddFourWindowCharges.recruit G P Q apart detour (by decide : 4≤5)
      (by decide : 2≤2) h room sufficient)
  have boundedL := exposure 0 room0
  have boundedR := exposure 2 room2
  change v 0+v 1+v 2+v 3+score 0 room0≤Fintype.card Z+20 at boundedL
  change v 2+v 3+v 4+v 5+score 2 room2≤Fintype.card Z+20 at boundedR
  have leftScore : score 0 room0≤Fintype.card Z+3 := by
    apply Nat.le_of_not_gt
    intro large
    apply (noFan 0 room0).false
    exact Classical.choice (FourRowNonconsecutive.recruit (row 0 room0) 2 (by decide)
      (consecutive_disjoint G P Q apart detour 0 room0) large)
  have split (h : Nat) (room : h+3≤5) :
      4*δ≤fourSum (fun i=>contacts P (A h room i).val)+
        fourSum (fun i=>contacts Q (A h room i).val)+score h room := by
    have total := four_split G minimum P Q apart (A h room)
    unfold fourSum at total ⊢
    dsimp only at total ⊢
    rw [exterior_rows G P Q apart (A h room) 0,exterior_rows G P Q apart (A h room) 1,
      exterior_rows G P Q apart (A h room) 2,exterior_rows G P Q apart (A h room) 3] at total
    exact total
  have l := split 0 room0
  have r := split 2 room2
  change 4*δ≤u 0+u 1+u 2+u 3+(v 0+v 1+v 2+v 3)+score 0 room0 at l
  change 4*δ≤u 2+u 3+u 4+u 5+(v 2+v 3+v 4+v 5)+score 2 room2 at r
  have lp : u 0+u 1+u 2+u 3≤p+4 := by
    let S := T.window (D:=3) ⟨0,by decide⟩
    exact (odd37FiveIncidence% Erdos556External.TwoPathExtension.family_budget)
      (fun _ _ e=>e.symm) P (forgetOutside P S) (fun i j=>(S.vertex j).property i) standard
      (fun r=>(A 0 room0 r).val) id (fun _ _ e=>e) (fun _=>rfl)
  have vBound (i : Fin 6) : v i≤5 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have order := split_order G P Q apart
  change Fintype.card V=p+5+2+Fintype.card Z at order
  have common : ∃ z : Fin 6,G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z) := by
    by_contra! absent
    have small (i : Fin 6) (di : i ≠ 2) (dj : i ≠ 3) : v i≤4 := by
      by_cases edge : G.Adj (Q.vertex i) (Q.vertex 2)
      · exact (fivePrior% Erdos556External.Odd39FiveDetour.contact_missing_bound) G Q i 3 dj
          (fun other=>absent i edge.symm other.symm)
      exact (fivePrior% Erdos556External.Odd39FiveDetour.contact_missing_bound) G Q i 2 di edge
    have s0 := small 0 (by decide) (by decide)
    have s1 := small 1 (by decide) (by decide)
    have middle : v 2+v 3≤6 := by
      by_contra excess
      have enough : 7≤contacts Q (Q.vertex 2)+contacts Q (Q.vertex 3) := by
        change 7≤v 2+v 3
        omega
      obtain ⟨z,x,y⟩ := (fivePrior% Erdos556External.Odd39FiveDetour.common_of_seven) G Q enough
      exact absent z x y
    omega
  obtain ⟨z,first,last⟩ := common
  have all := contacts_total G P Q apart standard
  change (∑ j : Fin 6,u j)≤p+6 at all
  rw [(fivePrior% Erdos556External.Odd39FiveDetour.six_sum)] at all
  have enough : p+6≤2*(u 2+u 3) := by omega
  exact standard (CommonNeighborExtension.extend_through_common (fun _ _ e=>e.symm)
    (fun _ e=>G.irrefl e) P (Q.vertex 2) (Q.vertex 3) (Q.vertex z)
    (fun e=>(by decide : (2 : Fin 6) ≠ 3) (Q.injective e))
    (fun i=>apart i 2) (fun i=>apart i 3) (fun i=>apart i z) first last.symm enough)

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+15≤4*δ) (long : 12≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 5
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,⟨fan⟩⟩ := recruit_window G minimum margin long P Q apart noStandard noDetour
    let A := firstRows T h room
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
      have bound := (odd37FiveIncidence% Erdos556External.TwoPathExtension.family_budget)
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
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤3*q+1 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤3*q+1
      omega
    have stronger : fourSum (fun r=>contacts Q (B r).val)≤15 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤15
      by_contra! excess
      have oneFull : contacts Q (Q.vertex one)=5 := by omega
      have twoFull : contacts Q (Q.vertex two)=5 := by omega
      have rich : 3≤contacts Q b.val.val := by omega
      let i : Fin 6 := ⟨h+fan.first.val,by have := fan.first.isLt;omega⟩
      let j : Fin 6 := ⟨h+fan.last.val,by have := fan.last.isLt;omega⟩
      have gap := fan.gap
      have firstRange := fan.first.isLt
      have lastRange := fan.last.isLt
      exact noDetour (close_dense G P Q apart h room i j
        (by change h≤h+fan.first.val;omega)
        (by change h+fan.first.val+2≤h+fan.last.val;omega)
        (by change h+fan.last.val≤h+3;omega)
        b (fan.starts 0) (fan.ends 0) rich one two rfl rfl oneFull twoFull)
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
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
      unfold fourSum at budgetB stronger
      dsimp only at budgetB stronger
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.Odd37FiveDetour
