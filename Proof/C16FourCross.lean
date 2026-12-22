module
import all Odd35LocalRoute
import all C16Q3Core
import all C24Q3CoveredCut

namespace Erdos556External.C16FourCross
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

private theorem single {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (absent : ¬OutsideExtension P Q)
    (r : Fin 5) (spoke : (r=1 ∧ G.Adj (Q.vertex 0) (Q.vertex 3)) ∨
      (r=3 ∧ G.Adj (Q.vertex 1) (Q.vertex 4)))
    (e02 : G.Adj (Q.vertex 0) (Q.vertex 2))
    (e24 : G.Adj (Q.vertex 2) (Q.vertex 4))
    (e04 : G.Adj (Q.vertex 0) (Q.vertex 4))
    (a : Fin 5) (different : r≠a) (z : Exterior P Q apart)
    (left : G.Adj (Q.vertex r) z.val.val) (right : G.Adj (Q.vertex a) z.val.val) : False := by
  have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have e34 : G.Adj (Q.vertex 3) (Q.vertex 4) := Q.step 3
  let label (a : Option (Fin 5)) := a.elim z.val.val Q.vertex
  have once : Function.Injective label := by
    intro a b equal
    cases a <;> cases b
    · rfl
    · exact (z.property _ (Subtype.ext equal.symm)).elim
    · exact (z.property _ (Subtype.ext equal)).elim
    exact congrArg some (Q.injective equal)
  have safe (a : Fin (p+1)) (b : Option (Fin 5)) : P.vertex a≠label b := by
    cases b
    · exact z.val.property a
    exact apart a _
  let routeEdge := fun x y => G.Adj (label x) (label y)
  rcases spoke with ⟨rfl,e03⟩|⟨rfl,e14⟩ <;> fin_cases a
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,none,some 1,some 2,some 3,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact right
    · exact left.symm
    · exact e12
    · exact e23
    · exact e34
  · exact different rfl
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 1,none,some 2,some 3,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact e01
    · exact left
    · exact right.symm
    · exact e23
    · exact e34
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 1,none,some 3,some 2,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact e01
    · exact left
    · exact right.symm
    · exact e23.symm
    · exact e24
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 3,some 2,some 1,none,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact e03
    · exact e23.symm
    · exact e12.symm
    · exact left
    · exact right.symm
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,none,some 3,some 2,some 1,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact right
    · exact left.symm
    · exact e23.symm
    · exact e12.symm
    · exact e14
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 2,some 1,none,some 3,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact e02
    · exact e12.symm
    · exact right
    · exact left.symm
    · exact e34
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 1,some 2,none,some 3,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact e01
    · exact e12
    · exact right
    · exact left.symm
    · exact e34
  · exact different rfl
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some 0) (some 4) rfl rfl
      [some 0,some 1,some 2,some 3,none,some 4] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 5 at t
    fin_cases t
    · exact e01
    · exact e12
    · exact e23
    · exact left
    · exact right.symm

private theorem double {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (absent : ¬OutsideExtension P Q)
    (r : Fin 5) (spoke : (r=1 ∧ G.Adj (Q.vertex 0) (Q.vertex 3)) ∨
      (r=3 ∧ G.Adj (Q.vertex 1) (Q.vertex 4)))
    (e02 : G.Adj (Q.vertex 0) (Q.vertex 2))
    (e24 : G.Adj (Q.vertex 2) (Q.vertex 4))
    (e04 : G.Adj (Q.vertex 0) (Q.vertex 4))
    (a : Fin 5) (different : r≠a) (z : Exterior P Q apart)
    (left : G.Adj (Q.vertex r) z.val.val) (w : Exterior P Q apart)
    (adjacent : G.Adj z.val.val w.val.val) (right : G.Adj (Q.vertex a) w.val.val) : False := by
  have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have e34 : G.Adj (Q.vertex 3) (Q.vertex 4) := Q.step 3
  let label (a : Option (Option (Fin 5))) := a.elim w.val.val (fun t=>t.elim z.val.val Q.vertex)
  have once : Function.Injective label := by
    intro a b equal
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        cases b with
        | none => exact (G.ne_of_adj adjacent equal.symm).elim
        | some b => exact (w.property b (Subtype.ext equal.symm)).elim
    | some a =>
      cases b with
      | none =>
        cases a with
        | none => exact (G.ne_of_adj adjacent equal).elim
        | some a => exact (w.property a (Subtype.ext equal)).elim
      | some b =>
        cases a <;> cases b
        · rfl
        · exact (z.property _ (Subtype.ext equal.symm)).elim
        · exact (z.property _ (Subtype.ext equal)).elim
        exact congrArg some (congrArg some (Q.injective equal))
  have safe (a : Fin (p+1)) (b : Option (Option (Fin 5))) : P.vertex a≠label b := by
    cases b with
    | none => exact w.val.property a
    | some b =>
      cases b with
      | none => exact z.val.property a
      | some b => exact apart a b
  let routeEdge := fun x y=>G.Adj (label x) (label y)
  rcases spoke with ⟨rfl,e03⟩|⟨rfl,e14⟩ <;> fin_cases a
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),none,some none,some (some 1),some (some 2),some (some 3),some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact right
    · exact adjacent.symm
    · exact left.symm
    · exact e12
    · exact e23
    · exact e34
  · exact different rfl
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),some (some 1),some none,none,some (some 2),some (some 3),some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact e01
    · exact left
    · exact adjacent
    · exact right.symm
    · exact e23
    · exact e34
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),some (some 1),some none,none,some (some 3),some (some 2),some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact e01
    · exact left
    · exact adjacent
    · exact right.symm
    · exact e23.symm
    · exact e24
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),some (some 3),some (some 2),some (some 1),some none,none,some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact e03
    · exact e23.symm
    · exact e12.symm
    · exact left
    · exact adjacent
    · exact right.symm
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),none,some none,some (some 3),some (some 2),some (some 1),some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact right
    · exact adjacent.symm
    · exact left.symm
    · exact e23.symm
    · exact e12.symm
    · exact e14
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),some (some 2),some (some 1),none,some none,some (some 3),some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact e02
    · exact e12.symm
    · exact right
    · exact adjacent.symm
    · exact left.symm
    · exact e34
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),some (some 1),some (some 2),none,some none,some (some 3),some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact e01
    · exact e12
    · exact right
    · exact adjacent.symm
    · exact left.symm
    · exact e34
  · exact different rfl
  · apply absent
    refine Odd35LocalRoute.extend G P Q label once safe (some (some 0)) (some (some 4)) rfl rfl
      [some (some 0),some (some 1),some (some 2),some (some 3),some none,none,some (some 4)] routeEdge ?_ (fun _ _ h=>h)
    refine ⟨by decide,by decide,rfl,rfl,by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact e01
    · exact e12
    · exact e23
    · exact left
    · exact adjacent
    · exact right.symm


private def edgeSet (r : Fin 5) : Option (Fin 5) → Option (Fin 5) → Prop
  | some a,some b =>
    a.val+1=b.val ∨ b.val+1=a.val ∨ ((a=0 ∨ a=2 ∨ a=4) ∧ (b=0 ∨ b=2 ∨ b=4) ∧ a≠b)
  | none,some a | some a,none => a=r
  | none,none => False

private instance (r : Fin 5) (a b : Option (Fin 5)) : Decidable (edgeSet r a b) := by
  cases a <;> cases b <;> unfold edgeSet <;> infer_instance

private def steer (r h : Fin 5) (forward : Bool) (d : Nat) : List (Option (Fin 5)) :=
  let L := if d≤4 then [some h,some 2,some r,none] else
    if h=0 then
      if r=1 then [some 0,some 4,some 3,some 2,some 1,none]
      else [some 0,some 1,some 2,some 4,some 3,none]
    else
      if r=1 then [some 4,some 3,some 2,some 0,some 1,none]
      else [some 4,some 0,some 1,some 2,some 3,none]
  if forward then L else L.reverse

private theorem onRoad (r h : Fin 5) (forward : Bool) (d : Fin 7)
    (center : r=1 ∨ r=3) (anchor : h=0 ∨ h=4) (big : 3≤d.val) :
    let R := steer r h forward d.val
    d.val≤R.length ∧ R.length≤d.val+1 ∧
      atIndex none R 0=(if forward then some h else none) ∧
      atIndex none R (R.length-1)=(if forward then none else some h) ∧
      Chain none R (edgeSet r) := by
  revert r h forward d center anchor big
  decide +kernel

private def band (n k : Nat) := (n+3≤k ∧ k≤n+6) ∨ (k+3≤n ∧ n≤k+6)
private instance (n k : Nat) : Decidable (band n k) := by unfold band;infer_instance
private def covered (p i : Nat) := (Finset.univ : Finset (Fin (p+1))).filter
  (fun t=>band i t.val ∨ band (i+7) t.val)

private theorem coveredSize (p i : Nat) (thin : (p=10 ∧ i≤3) ∨ (p=13 ∧ (i=0 ∨ i=6))) :
    p≤(covered p i).card+4 := by
  have cases : ∀ p i : Fin 14, ((p.val=10 ∧ i.val≤3) ∨ (p.val=13 ∧ (i.val=0 ∨ i.val=6))) →
      p.val≤(covered p.val i.val).card+4 := by decide +kernel
  exact cases ⟨p,by omega⟩ ⟨i,by omega⟩ thin

private theorem guard {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (absent : ¬OutsideExtension P Q)
    (r : Fin 5) (spoke : (r=1 ∧ G.Adj (Q.vertex 0) (Q.vertex 3)) ∨
      (r=3 ∧ G.Adj (Q.vertex 1) (Q.vertex 4)))
    (e02 : G.Adj (Q.vertex 0) (Q.vertex 2))
    (e24 : G.Adj (Q.vertex 2) (Q.vertex 4))
    (e04 : G.Adj (Q.vertex 0) (Q.vertex 4))
    (h : Fin 5) (anchor : h=0 ∨ h=4) (i k : Fin (p+1)) (close : band i.val k.val)
    (link : G.Adj (P.vertex i) (Q.vertex h)) (z : Exterior P Q apart)
    (touch : G.Adj (Q.vertex r) z.val.val) (adjacent : G.Adj z.val.val (P.vertex k)) : False := by
  have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have e34 : G.Adj (Q.vertex 3) (Q.vertex 4) := Q.step 3
  let label (a : Option (Fin 5)) := a.elim z.val.val Q.vertex
  have once : Function.Injective label := by
    intro a b equal
    cases a <;> cases b
    · rfl
    · exact (z.property _ (Subtype.ext equal.symm)).elim
    · exact (z.property _ (Subtype.ext equal)).elim
    exact congrArg some (Q.injective equal)
  have safe (a : Fin (p+1)) (b : Option (Fin 5)) : P.vertex a≠label b := by
    cases b
    · exact z.val.property a
    exact apart a _
  have physical (a b : Option (Fin 5)) (e : edgeSet r a b) : G.Adj (label a) (label b) := by
    cases a with
    | none =>
      cases b with
      | none => exact e.elim
      | some b => change b=r at e;subst b;exact touch.symm
    | some a =>
      cases b with
      | none => change a=r at e;subst a;exact touch
      | some b =>
        change a.val+1=b.val ∨ b.val+1=a.val ∨ ((a=0 ∨ a=2 ∨ a=4) ∧ (b=0 ∨ b=2 ∨ b=4) ∧ a≠b) at e
        fin_cases a <;> fin_cases b <;> (first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact e34 | exact e34.symm | exact e02 | exact e02.symm | exact e04 | exact e04.symm | exact e24 | exact e24.symm | (exfalso;revert e;decide +kernel))
  have center : r=1 ∨ r=3 := spoke.imp And.left And.left
  have blocked (f : Bool) (a b : Fin (p+1)) (lo : a.val+3≤b.val) (hi : b.val≤a.val+6)
      (first : G.Adj (P.vertex a) (label (if f then some h else none)))
      (last : G.Adj (label (if f then none else some h)) (P.vertex b)) : False := by
    let d := b.val-a.val
    let R := steer r h f d
    obtain ⟨low,high,firstTag,lastTag,chain⟩ := onRoad r h f ⟨d,by omega⟩ center anchor (by dsimp [d];omega)
    change d≤R.length at low
    change R.length≤d+1 at high
    let n := R.length-1
    have size : R.length=n+1 := by omega
    obtain ⟨U,tags⟩ := carrier G label once none R (edgeSet r) chain physical n size
    have fresh (x : Fin (p+1)) (y : Fin (n+1)) : P.vertex x≠U.vertex y := by
      rw [tags];exact safe _ _
    have aTag : U.vertex ⟨0,by omega⟩=label (if f then some h else none) := by
      rw [tags];exact congrArg _ firstTag
    have bTag : U.vertex ⟨n,by omega⟩=label (if f then none else some h) := by
      rw [tags];exact congrArg _ lastTag
    exact standard (bridge_detour P U fresh a b (by omega) (by omega) (by omega) (by rwa [aTag]) (by rwa [bTag]))
  rcases close with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact blocked true i k lo hi link adjacent
  exact blocked false k i lo hi adjacent.symm link.symm

theorem exclude {V : Type u} [Fintype V] {p δ links : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (absent : ¬OutsideExtension P Q)
    (r : Fin 5) (spoke : (r=1 ∧ G.Adj (Q.vertex 0) (Q.vertex 3)) ∨
      (r=3 ∧ G.Adj (Q.vertex 1) (Q.vertex 4)))
    (e02 : G.Adj (Q.vertex 0) (Q.vertex 2))
    (e24 : G.Adj (Q.vertex 2) (Q.vertex 4))
    (e04 : G.Adj (Q.vertex 0) (Q.vertex 4))
    (minimum : ∀ x,δ≤degree G.Adj x) (floor : 11≤δ) (pay : 8≤links)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (start finish : Fin (p+1)) (gap : start.val+7=finish.val)
    (thin : (p=10 ∧ start.val≤3) ∨ (p=13 ∧ (start.val=0 ∨ start.val=6)))
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex finish))
    (D : Set (Exterior P Q apart)) [Fintype ↥D]
    (small : Fintype.card ↥D≤1)
    (outsideD : ∀ z : Exterior P Q apart,G.Adj (Q.vertex r) z.val.val → z∉D)
    (contact : ∀ z : Exterior P Q apart,z∉D → ∃ s,G.Adj (Q.vertex s) z.val.val) : False := by
  classical
  have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have e34 : G.Adj (Q.vertex 3) (Q.vertex 4) := Q.step 3
  have center : r=1 ∨ r=3 := spoke.imp And.left And.left
  have enough : contacts P (Q.vertex r)+contacts Q (Q.vertex r)<δ := by
    have inside : contacts Q (Q.vertex r)≤4 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q r
    have outside : contacts P (Q.vertex r)≤6 := by
      apply C16Sprig.bounded G P standard (by omega) _ _ _ (fun t=>apart t r) (fun t=>apart t 0)
        (fun t=>apart t 4) start finish (.inl gap) enter leave
      rcases center with rfl|rfl
      · exact .inr (.inl ⟨e01.symm,Q.vertex 2,fun t=>apart t 2,e12,e02.symm⟩)
      exact .inr (.inr ⟨e34,Q.vertex 2,fun t=>apart t 2,e23.symm,e24⟩)
    omega
  let keep := covered p start.val
  have few : p+2+Fintype.card ↥D<links+keep.card := by
    have many : p≤keep.card+4 := coveredSize p start.val thin
    omega
  have safe (t : Fin (p+1)) (member : t∈keep) (z : Exterior P Q apart)
      (adjacent : G.Adj (Q.vertex r) z.val.val) (touch : G.Adj z.val.val (P.vertex t)) : False := by
    rcases (Finset.mem_filter.mp member).2 with a|a
    · exact guard G P Q apart standard absent r spoke e02 e24 e04 0 (.inl rfl) start t a enter z adjacent touch
    rw [gap] at a
    exact guard G P Q apart standard absent r spoke e02 e24 e04 4 (.inr rfl) finish t a leave.symm z adjacent touch
  let Z := Exterior P Q apart
  let missValue (z : ↥D) := z.val.val.val
  let removedPath := (Finset.univ \ keep).map ⟨P.vertex,P.injective⟩
  let cut : Set V := ((removedPath : Set V) ∪ {Q.vertex r}) ∪ Set.range missValue
  have cutCount : cut.ncard<links := by
    have missInj : Function.Injective missValue := fun _ _ eq=>Subtype.ext (Subtype.ext (Subtype.ext eq))
    have first := Set.ncard_union_le (removedPath : Set V) ({Q.vertex r} : Set V)
    have total := Set.ncard_union_le ((removedPath : Set V) ∪ ({Q.vertex r} : Set V)) (Set.range missValue)
    rw [Set.ncard_coe_finset,Set.ncard_singleton] at first
    rw [Set.ncard_range_of_injective missInj,Nat.card_eq_fintype_card] at total
    have size : removedPath.card+keep.card=p+1 := by
      dsimp only [removedPath]
      rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      have room := (Finset.card_le_univ keep).trans_eq (Fintype.card_fin _)
      omega
    have count := total.trans (Nat.add_le_add_right first _)
    change cut.ncard ≤ removedPath.card+1+Fintype.card ↥D at count
    omega
  let Left (a : ↥cutᶜ) := ∃ z : Z,z.val.val=a.val ∧ G.Adj (Q.vertex r) z.val.val
  have uncovered (u : ↥cutᶜ) (z : Z) (same : z.val.val=u.val) : z∉D :=
    fun hit=>u.property (.inr ⟨⟨z,hit⟩,same⟩)
  have step (u v : ↥cutᶜ) (edge : (G.induce cutᶜ).Adj u v) (onLeft : Left u) : Left v := by
    obtain ⟨a,au,adjA⟩ := onLeft
    by_cases onQ : ∃ s : Fin 5,Q.vertex s=v.val
    · obtain ⟨s,same⟩ := onQ
      have ne : r≠s := by
        intro e
        apply v.property
        exact .inl (.inr (Set.mem_singleton_iff.mpr (same.symm.trans (congrArg Q.vertex e.symm))))
      exfalso
      apply single G P Q apart standard absent r spoke e02 e24 e04 s ne a adjA
      rw [au,same]
      exact (show G.Adj u.val v.val from edge).symm
    have freshP (i : Fin (p+1)) : P.vertex i≠v.val := by
      intro equal
      by_cases kept : i∈keep
      · apply safe i kept a adjA
        rw [au,equal]
        exact edge
      apply v.property
      exact .inl (.inl (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,kept⟩,equal⟩))
    let b : Z := ⟨⟨v.val,freshP⟩,fun s eq=>onQ ⟨s,congrArg Subtype.val eq⟩⟩
    obtain ⟨s,adjB⟩  := contact b (uncovered v b rfl)
    by_cases same : r=s
    · subst s
      exact ⟨b,rfl,adjB⟩
    have ab : G.Adj a.val.val b.val.val := by rw [au];exact edge
    exact (double G P Q apart standard absent r spoke e02 e24 e04 s same a adjA b ab adjB).elim
  let core : Outside P := ⟨Q.vertex r,fun i=>apart i r⟩
  have delta := minimum (Q.vertex r)
  rw [ShortWindowDetours.two_path_degree_split G P Q apart core,
    exterior_rows G P Q apart (fun _=>core) 0] at delta
  change δ≤contacts P (Q.vertex r)+contacts Q (Q.vertex r)+
    Fintype.card {z : Z // G.Adj (Q.vertex r) z.val.val} at delta
  have neighbors : 0<Fintype.card {z : Z // G.Adj (Q.vertex r) z.val.val} := by omega
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp neighbors
  have available := outsideD u.val u.property
  have notCutU : u.val.val.val∉cut := by
    rintro ((inOmit|eq)|⟨z,eq⟩)
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp inOmit
      exact u.val.val.property i eq
    · exact u.val.property r (Subtype.ext (Set.mem_singleton_iff.mp eq).symm)
    have same : z.val=u.val := Subtype.ext (Subtype.ext eq)
    exact available (same ▸ z.property)
  have notCutV : Q.vertex 0∉cut := by
    rintro ((inOmit|eq)|⟨z,eq⟩)
    · obtain ⟨i,_,eq⟩ := Finset.mem_map.mp inOmit
      exact apart i 0 eq
    · have same := Q.injective (Set.mem_singleton_iff.mp eq)
      rcases center with rfl|rfl <;> contradiction
    exact z.val.property 0 (Subtype.ext eq.symm)
  let a : ↥cutᶜ := ⟨u.val.val.val,notCutU⟩
  let b : ↥cutᶜ := ⟨Q.vertex 0,notCutV⟩
  obtain ⟨walk⟩ := (connected cut cutCount).preconnected a b
  have stays {a b : ↥cutᶜ} (route : (G.induce cutᶜ).Walk a b) : Left a → Left b := by
    induction route with
    | nil => exact id
    | @cons a b c edge suffix ih => exact fun left=>ih (step a b edge left)
  obtain ⟨v,hit,_⟩ := stays walk ⟨u.val,rfl,u.property⟩
  exact v.property 0 (Subtype.ext hit.symm)

#print axioms exclude
end Erdos556External.C16FourCross
