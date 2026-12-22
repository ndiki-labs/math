module
import all C14ThreeNeighbors
import all Odd34FanPhysical
namespace Erdos556External.C14FanPaths
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C14RouteData C14DualData C14Separation C14DualKeep ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
universe u

def single (m : Fin 7) (x y : Fin 6) : Option (Fin 6)→Option (Fin 6)→Prop
 | some a,some b => adj m a b
 | some a,none => a=x ∨ a=y
 | none,some a => a=x ∨ a=y
 | none,none => False
instance (m : Fin 7) (x y : Fin 6) (a b : Option (Fin 6)) : Decidable (single m x y a b) := by
  cases a <;> cases b <;> unfold single <;> infer_instance

abbrev Pair := Option (Option (Fin 6))
def joint (m : Fin 7) (x y : Fin 6) : Pair→Pair→Prop
 | some a,some b => single m x x a b
 | some a,none => a=none ∨ a=some y
 | none,some a => a=none ∨ a=some y
 | none,none => False
instance (m : Fin 7) (x y : Fin 6) (a b : Pair) : Decidable (joint m x y a b) := by
  cases a <;> cases b <;> unfold joint <;> infer_instance

def Enough (xs : List Pair) (e : Pair→Pair→Prop) :=
  5≤xs.length ∧ xs.length≤7 ∧ atIndex (some (some 0)) xs 0=some (some 0) ∧
  atIndex (some (some 0)) xs (xs.length-1)=some (some 3) ∧ Chain (some (some 0)) xs e
instance (xs : List Pair) (e : Pair→Pair→Prop) [∀ a b,Decidable (e a b)] : Decidable (Enough xs e) := by
  unfold Enough; infer_instance

def walk1 (m : Fin 7) (a b : Fin 4) : List (Option (Fin 6)) :=
  match m.val,a.val,b.val with
  | 4,0,1 => [some 0, some 1, none, some 4, some 2, some 3]
  | 4,0,2 => [some 0, some 4, none, some 2, some 3]
  | 4,0,3 => [some 0, some 4, none, some 5, some 2, some 3]
  | 4,1,0 => [some 0, some 1, none, some 4, some 2, some 3]
  | 4,1,2 => [some 0, some 1, none, some 2, some 3]
  | 4,1,3 => [some 0, some 1, none, some 5, some 2, some 3]
  | 4,2,0 => [some 0, some 4, none, some 2, some 3]
  | 4,2,1 => [some 0, some 1, none, some 2, some 3]
  | 4,2,3 => [some 0, some 5, none, some 2, some 3]
  | 4,3,0 => [some 0, some 4, none, some 5, some 2, some 3]
  | 4,3,1 => [some 0, some 1, none, some 5, some 2, some 3]
  | 4,3,2 => [some 0, some 5, none, some 2, some 3]
  | 5,0,1 => [some 0, some 1, none, some 4, some 3]
  | 5,0,2 => [some 0, some 4, none, some 2, some 3]
  | 5,0,3 => [some 0, some 4, none, some 5, some 3]
  | 5,1,0 => [some 0, some 1, none, some 4, some 3]
  | 5,1,2 => [some 0, some 1, none, some 2, some 3]
  | 5,1,3 => [some 0, some 1, none, some 5, some 3]
  | 5,2,0 => [some 0, some 4, none, some 2, some 3]
  | 5,2,1 => [some 0, some 1, none, some 2, some 3]
  | 5,2,3 => [some 0, some 5, none, some 2, some 3]
  | 5,3,0 => [some 0, some 4, none, some 5, some 3]
  | 5,3,1 => [some 0, some 1, none, some 5, some 3]
  | 5,3,2 => [some 0, some 5, none, some 2, some 3]
  | 6,0,1 => [some 0, some 1, none, some 4, some 3]
  | 6,0,2 => [some 0, some 1, some 2, none, some 4, some 3]
  | 6,0,3 => [some 0, some 1, some 4, none, some 5, some 3]
  | 6,1,0 => [some 0, some 1, none, some 4, some 3]
  | 6,1,2 => [some 0, some 1, none, some 2, some 3]
  | 6,1,3 => [some 0, some 1, none, some 5, some 3]
  | 6,2,0 => [some 0, some 1, some 2, none, some 4, some 3]
  | 6,2,1 => [some 0, some 1, none, some 2, some 3]
  | 6,2,3 => [some 0, some 1, some 2, none, some 5, some 3]
  | 6,3,0 => [some 0, some 1, some 4, none, some 5, some 3]
  | 6,3,1 => [some 0, some 1, none, some 5, some 3]
  | 6,3,2 => [some 0, some 1, some 2, none, some 5, some 3]
  | _,_,_ => []

def walk2 (m : Fin 7) (a b : Fin 4) : List Pair :=
  match m.val,a.val,b.val with
  | 4,1,0 => [some (some 0), some (some 1), some (none), none, some (some 4), some (some 2), some (some 3)]
  | 4,1,2 => [some (some 0), some (some 1), some (none), none, some (some 2), some (some 3)]
  | 4,1,3 => [some (some 0), some (some 1), some (none), none, some (some 5), some (some 2), some (some 3)]
  | 4,2,0 => [some (some 0), some (some 4), none, some (none), some (some 2), some (some 3)]
  | 4,2,1 => [some (some 0), some (some 1), none, some (none), some (some 2), some (some 3)]
  | 4,2,3 => [some (some 0), some (some 5), none, some (none), some (some 2), some (some 3)]
  | 5,1,0 => [some (some 0), some (some 1), some (none), none, some (some 4), some (some 3)]
  | 5,1,2 => [some (some 0), some (some 1), some (none), none, some (some 2), some (some 3)]
  | 5,1,3 => [some (some 0), some (some 1), some (none), none, some (some 5), some (some 3)]
  | 5,2,0 => [some (some 0), some (some 4), none, some (none), some (some 2), some (some 3)]
  | 5,2,1 => [some (some 0), some (some 1), none, some (none), some (some 2), some (some 3)]
  | 5,2,3 => [some (some 0), some (some 5), none, some (none), some (some 2), some (some 3)]
  | 6,1,0 => [some (some 0), some (some 1), some (none), none, some (some 4), some (some 3)]
  | 6,1,2 => [some (some 0), some (some 1), some (none), none, some (some 2), some (some 3)]
  | 6,1,3 => [some (some 0), some (some 1), some (none), none, some (some 5), some (some 3)]
  | 6,2,0 => [some (some 0), some (some 1), some (some 2), some (none), none, some (some 4), some (some 3)]
  | 6,2,1 => [some (some 0), some (some 1), none, some (none), some (some 2), some (some 3)]
  | 6,2,3 => [some (some 0), some (some 1), some (some 2), some (none), none, some (some 5), some (some 3)]
  | _,_,_ => []

theorem checkSingle : ∀ m : Fin 7,4≤m.val → ∀ a b : Fin 4,a≠b →
    Detour (q:=3) (some 0) (some 3) (walk1 m a b) (single m (row m a) (row m b)) := by
  decide +kernel

theorem checkPair : ∀ m : Fin 7,4≤m.val → ∀ a b : Fin 4,(a=1 ∨ a=2) → a≠b →
    Enough (walk2 m a b) (joint m (row m a) (row m b)) := by
  decide +kernel

def bond (m : Fin 7) (x y : Fin 6) := adj m x y ∨ x=4 ∧ y=5
instance (m : Fin 7) (x y : Fin 6) : Decidable (bond m x y) := by unfold bond; infer_instance

theorem checkBond : ∀ m : Fin 7,4≤m.val → m≠5 →
    Detour (q:=3) 0 3 (if m=4 then [0,4,5,2,3] else [0,1,4,5,3]) (bond m) := by
  decide +kernel
#print axioms checkSingle
#print axioms checkPair
#print axioms checkBond

theorem option_inj {V : Type u} {α : Type} {F : α→V} (inj : Function.Injective F)
    {z : V} (fresh : ∀ a,F a≠z) : Function.Injective (fun a : Option α=>a.elim z F) := by
  rintro (_|a) (_|b) h
  · rfl
  · exact (fresh b h.symm).elim
  · exact (fresh a h).elim
  exact congrArg some (inj h)

theorem option_link {V : Type u} {G : SimpleGraph V}
    {F : Fin 6→V} {m : Fin 7} (edges : ∀ x y,adj m x y → G.Adj (F x) (F y))
    {a b : Fin 6} {z : V} (left : G.Adj (F a) z) (right : G.Adj (F b) z)
    (x y : Option (Fin 6)) (h : single m a b x y) : G.Adj (x.elim z F) (y.elim z F) := by
  cases x with
  | none =>
    cases y with
    | none => exact h.elim
    | some y =>
      change y=a ∨ y=b at h
      rcases h with rfl|rfl
      exact left.symm
      exact right.symm
  | some x =>
    cases y with
    | none =>
      change x=a ∨ x=b at h
      rcases h with rfl|rfl
      exact left
      exact right
    | some y => exact edges x y h

variable {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 4} {m : Fin 7} {F : Fin 6→V}

theorem unique (strong : 4≤m.val) (data : Support P Q m F)
    (detour : ¬OutsideExtension P Q) (a b : Fin 4) (ab : a≠b)
    (z : V) (off : ∀ i,P.vertex i≠z) (fresh : ∀ x,F x≠z)
    (left : G.Adj (F (row m a)) z) (right : G.Adj (F (row m b)) z) : False := by
  have all (x : Fin 6) : active m x := .inr strong
  have inj : Function.Injective F := fun x y=>data.once x y (all x) (all y)
  apply detour
  refine Odd35LocalRoute.extend G P Q (fun x : Option (Fin 6)=>x.elim z F)
    (option_inj inj fresh) ?_ (some 0) (some 3) data.first data.last _ _
    (checkSingle m strong a b ab) (option_link data.physical left right)
  intro i x
  cases x with
  | none => exact off i
  | some x => exact data.away i x (all x)

theorem across (strong : 4≤m.val) (data : Support P Q m F)
    (roof : p≤11) (absent : ¬ExtendsBy P (13-p)) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ i.val+7=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (a b : Fin 4) (center : a=1 ∨ a=2) (ab : a≠b)
    (z w : V) (off : ∀ i,P.vertex i≠z) (off' : ∀ i,P.vertex i≠w)
    (fresh : ∀ x,F x≠z) (fresh' : ∀ x,F x≠w)
    (left : G.Adj (F (row m a)) z) (step : G.Adj z w) (right : G.Adj (F (row m b)) w) :
    False := by
  have all (x : Fin 6) : active m x := .inr strong
  have inj : Function.Injective F := fun x y=>data.once x y (all x) (all y)
  let singleF := fun x : Option (Fin 6)=>x.elim z F
  let label := fun x : Pair=>x.elim w singleF
  have once : Function.Injective label := by
    refine option_inj (option_inj inj fresh) ?_
    rintro (_|x)
    · exact G.ne_of_adj step
    exact fresh' x
  have clear (s : Fin (p+1)) : ∀ x : Pair,P.vertex s≠label x := by
    rintro (_|(_|x))
    · exact off' s
    · exact off s
    exact data.away s x (all x)
  let e := joint m (row m a) (row m b)
  have physical (x y : Pair) (h : e x y) : G.Adj (label x) (label y) := by
    cases x with
    | none =>
      cases y with
      | none => exact h.elim
      | some y =>
        change y=none ∨ y=some (row m b) at h
        rcases h with rfl|rfl
        exact step.symm
        exact right.symm
    | some x =>
      cases y with
      | none =>
        change x=none ∨ x=some (row m b) at h
        rcases h with rfl|rfl
        exact step
        exact right
      | some y => exact option_link data.physical left left x y h
  let R := walk2 m a b
  have fit : Enough R e := checkPair m strong a b center ab
  obtain ⟨lo,hi,start,finish,valid⟩ := fit
  by_cases small : R.length≤6
  · exact detour (Odd35LocalRoute.extend G P Q label once clear (some (some 0)) (some (some 3))
      data.first data.last R e ⟨lo,small,start,finish,valid⟩ physical)
  obtain ⟨T,vertices⟩ := carrier G label once (some (some 0)) R e valid physical 6 (by omega)
  apply absent
  apply C16Splice.insert G P T _ i j (by omega) (by omega) (by omega)
  · rw [vertices]; change G.Adj (P.vertex i) (label (atIndex _ R 0))
    rw [start];exact (show G.Adj (P.vertex i) (F 0) by rw [data.first];exact enter)
  · rw [vertices]; change G.Adj (label (atIndex _ R 6)) (P.vertex j)
    rw [show R.length-1=6 by omega] at finish;rw [finish]
    exact (show G.Adj (F 3) (P.vertex j) by rw [data.last];exact leave)
  intro s t;rw [vertices];exact clear s _

theorem noBond (strong : 4≤m.val) (data : Support P Q m F)
    (detour : ¬OutsideExtension P Q) (other : m≠5)
    (edge : G.Adj (F 4) (F 5)) : False := by
  have all (x : Fin 6) : active m x := .inr strong
  have inj : Function.Injective F := fun x y=>data.once x y (all x) (all y)
  apply detour
  refine Odd35LocalRoute.extend G P Q F inj (fun i x=>data.away i x (all x))
    0 3 data.first data.last _ _ (checkBond m strong other) ?_
  intro x y h
  rcases h with h|⟨rfl,rfl⟩
  · exact data.physical x y h
  exact edge
#print axioms noBond
#print axioms unique
#print axioms across
end Erdos556External.C14FanPaths

namespace Erdos556External.C14FanRows
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C14RouteData C14DualData C14Separation C14DualKeep ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

variable {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 4} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    {m : Fin 7} {F : Fin 6→V}

theorem row_eq : ∀ m : Fin 7,4≤m.val →
    row m 0=4 ∧ row m 1=1 ∧ row m 2=2 ∧ row m 3=5 ∧ loss m=2 := by decide +kernel

theorem bookends : ∀ m : Fin 7,4≤m.val →
    (m≠6 → adj m 0 4 ∧ adj m 0 5) ∧ (m≠4 → adj m 3 4 ∧ adj m 3 5) := by decide +kernel

noncomputable def outer [Fintype V] (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (F : Fin 6→V) (m : Fin 7) (K : Finset (Exterior P Q apart)) (r : Fin 4) :=
  (Finset.univ : Finset (Exterior P Q apart)).filter
    (fun z=>G.Adj (F (row m r)) z.val.val ∧ z∉K)

theorem tag_fresh (b c : Exterior P Q apart) (data : Support P Q m F)
    (left : F 4=b.val.val) (right : F 5=c.val.val)
    (z : Exterior P Q apart) (hz : z∉({b,c} : Finset _)) (x : Fin 6) :
    F x≠z.val.val := by
  intro eq
  have cases : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact z.property 0 (Subtype.ext (data.first.symm.trans eq))
  · exact z.property 1 (Subtype.ext (data.one.symm.trans eq))
  · exact z.property 2 (Subtype.ext (data.two.symm.trans eq))
  · exact z.property 3 (Subtype.ext (data.last.symm.trans eq))
  · exact hz (Finset.mem_insert.mpr (.inl (Subtype.ext (Subtype.ext (eq.symm.trans left)))))
  exact hz (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr
    (Subtype.ext (Subtype.ext (eq.symm.trans right))))))

theorem internal [Fintype V] (b c : Exterior P Q apart) (different : b≠c)
    (strong : 4≤m.val) (data : Support P Q m F)
    (left : F 4=b.val.val) (right : F 5=c.val.val)
    (detour : ¬OutsideExtension P Q)
    (H : Fin 4 → Finset (Exterior P Q apart))
    (defH : ∀ r, H r=({b,c} : Finset (Exterior P Q apart)).filter
      (fun z=>G.Adj (F (row m r)) z.val.val)) :
    (H 0).card+(H 1).card+(H 2).card+(H 3).card≤2 := by
  classical
  let K : Finset (Exterior P Q apart) := {b,c}
  have size : K.card=2 := by simp [K,different]
  obtain ⟨e0,e1,e2,e3,_⟩ := row_eq m strong
  have split (r : Fin 4) (z : Exterior P Q apart) (h : z∈H r) :
      (z=b ∨ z=c) ∧ G.Adj (F (row m r)) z.val.val := by
    rw [defH] at h
    simpa only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] using h
  have bound (r : Fin 4) : (H r).card≤2 := by
    rw [←size,defH];exact Finset.card_le_card (Finset.filter_subset _ _)
  have van1 (h : m≠6) : (H 1).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨hz,hit⟩ := split _ _ member
    rw [e1,data.one] at hit
    have first : G.Adj (Q.vertex 0) z.val.val := by
      obtain ⟨hb,hc⟩ := (bookends m strong).1 h
      rcases hz with rfl|rfl
      · rw [←left,←data.first];exact data.physical _ _ hb
      rw [←right,←data.first];exact data.physical _ _ hc
    exact consecutive_disjoint G P Q apart detour 0 (by decide) 0 1 (by decide) z ⟨first,hit⟩
  have van2 (h : m≠4) : (H 2).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    obtain ⟨hz,hit⟩ := split _ _ member
    rw [e2,data.two] at hit
    have last : G.Adj (Q.vertex 3) z.val.val := by
      obtain ⟨hb,hc⟩ := (bookends m strong).2 h
      rcases hz with rfl|rfl
      · rw [←left,←data.last];exact data.physical _ _ hb
      rw [←right,←data.last];exact data.physical _ _ hc
    exact consecutive_disjoint G P Q apart detour 0 (by decide) 2 3 (by decide) z ⟨hit,last⟩
  have outer0 (z : Exterior P Q apart) (h : z∈H 0) :
      z=c ∧ G.Adj (F 4) (F 5) := by
    obtain ⟨hz,hit⟩ := split _ _ h
    rw [e0] at hit
    rcases hz with rfl|rfl
    · exact (G.ne_of_adj hit left).elim
    rw [right]
    exact ⟨rfl,hit⟩
  have outer3 (z : Exterior P Q apart) (h : z∈H 3) :
      z=b ∧ G.Adj (F 4) (F 5) := by
    obtain ⟨hz,hit⟩ := split _ _ h
    rw [e3] at hit
    rcases hz with rfl|rfl
    · rw [left];exact ⟨rfl,hit.symm⟩
    exact (G.ne_of_adj hit right).elim
  by_cases same : m=5
  · have h0 : (H 0).card≤1 := Finset.card_le_one.mpr (fun x hx y hy=>
      (outer0 x hx).1.trans (outer0 y hy).1.symm)
    have h3 : (H 3).card≤1 := Finset.card_le_one.mpr (fun x hx y hy=>
      (outer3 x hx).1.trans (outer3 y hy).1.symm)
    have h1 := van1 (by omega)
    have h2 := van2 (by omega)
    omega
  have avoid := C14FanPaths.noBond strong data detour same
  have h0 : (H 0).card=0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    (fun z h=>avoid (outer0 z h).2))
  have h3 : (H 3).card=0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    (fun z h=>avoid (outer3 z h).2))
  by_cases last : m=6
  · have h2 := van2 (by omega)
    have h1 := bound 1
    omega
  have h1 := van1 last
  have h2 := bound 2
  omega
#print axioms internal

noncomputable def reserve [Fintype V] (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (F : Fin 6→V) (m : Fin 7) (K : Finset (Exterior P Q apart)) :=
  let S := outer Q apart F m K
  (Finset.univ : Finset (Exterior P Q apart)) \ (K ∪ (((S 0 ∪ S 1) ∪ S 2) ∪ S 3))

theorem budget [Fintype V] {δ surplus : Nat}
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (b c : Exterior P Q apart) (different : b≠c)
    (strong : 4≤m.val) (data : Support P Q m F)
    (left : F 4=b.val.val) (right : F 5=c.val.val)
    (detour : ¬OutsideExtension P Q) :
    p+7+(reserve Q apart F m {b,c}).card+surplus≤12+(∑ a : Fin 4,contacts P (F (row m a))) := by
  classical
  let Z := Exterior P Q apart
  let K : Finset Z := {b,c}
  let S := outer Q apart F m K
  let A (a : Fin 4) : Outside P := ⟨F (row m a),fun i=>data.away i _ (.inr strong)⟩
  let E (a : Fin 4) (z : Z) := G.Adj (F (row m a)) z.val.val
  let H (a : Fin 4) := K.filter (E a)
  have tags := internal b c different strong data left right detour H (fun _=>rfl)
  have count (r : Fin 4) : Fintype.card {z // E r z} ≤ (S r).card+(H r).card := by
    have eq : Fintype.card {z // E r z}=((Finset.univ : Finset Z).filter (E r)).card :=
      (c14ThreeFanFact% Erdos556External.TwoPathExtension.filter_card) _
    rw [eq]
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le (S r) (H r))
    intro z hz
    have e := (Finset.mem_filter.mp hz).2
    by_cases tag : z∈K
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨tag,e⟩))
    exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,tag⟩))
  have dis (x y : Fin 4) (ne : x≠y) : (S x∩S y).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z h
    obtain ⟨hx,hy⟩ := Finset.mem_inter.mp h
    obtain ⟨_,zx,fresh⟩ := Finset.mem_filter.mp hx
    exact C14FanPaths.unique strong data detour x y ne _ z.val.property
      (tag_fresh b c data left right z fresh) zx (Finset.mem_filter.mp hy).2.1
  let U := (((S 0∪S 1)∪S 2)∪S 3)
  have free (r : Fin 4) : Disjoint K (S r) :=
    Finset.disjoint_left.mpr (fun _ h1 h2=>(Finset.mem_filter.mp h2).2.2 h1)
  have separate : Disjoint K U := by
    unfold U; simp only [Finset.disjoint_union_right,free,and_self]
  have size : K.card=2 := by simp [K,different]
  have rest : (K∪U).card+(reserve Q apart F m {b,c}).card=Fintype.card Z := by
    change (K∪U).card+((Finset.univ : Finset Z) \ (K∪U)).card=Fintype.card Z
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have limit := Finset.card_le_univ (K∪U)
    omega
  rw [Finset.card_union_of_disjoint separate,size] at rest
  have ledger := (c14ThreeFanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
  change (S 0).card+(S 1).card+(S 2).card+(S 3).card≤
    U.card+(S 0∩S 1).card+(S 0∩S 2).card+(S 0∩S 3).card+
      (S 1∩S 2).card+(S 1∩S 3).card+(S 2∩S 3).card at ledger
  rw [dis 0 1 (by decide),dis 0 2 (by decide),dis 0 3 (by decide),
      dis 1 2 (by decide),dis 1 3 (by decide),dis 2 3 (by decide)] at ledger
  have bound_ext : (Fintype.card {z // E 0 z}+Fintype.card {z // E 1 z}+
      Fintype.card {z // E 2 z}+Fintype.card {z // E 3 z})+
        (reserve Q apart F m {b,c}).card≤Fintype.card Z := by
    have a0 := count 0
    have a1 := count 1
    have a2 := count 2
    have a3 := count 3
    omega
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have sparse (z : Exterior P Q apart) : contacts Q z.val.val≤2 := by
    have degree := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift z.val z.property
    change 2*contacts Q z.val.val≤5 at degree
    omega
  have bound_q : fourSum (fun r=>contacts Q (A r).val)≤10 := by
    obtain ⟨e0,e1,e2,e3,_⟩ := row_eq m strong
    unfold fourSum
    dsimp only [A]
    rw [e0,e1,e2,e3,left,right,data.one,data.two]
    have h1 : contacts Q (Q.vertex 1)≤3 :=
      contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q 1
    have h2 : contacts Q (Q.vertex 2)≤3 :=
      contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q 2
    have h0 := sparse b
    have h3 := sparse c
    omega
  have normalized : 4*δ≤fourSum (fun r=>contacts P (A r).val)+
      fourSum (fun r=>contacts Q (A r).val)+
      (Fintype.card {z // E 0 z}+Fintype.card {z // E 1 z}+
        Fintype.card {z // E 2 z}+Fintype.card {z // E 3 z}) := by
    have counted := four_split G minimum P Q apart A
    unfold fourSum at counted ⊢
    dsimp only at counted ⊢
    rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
      exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
    exact counted
  have order := split_order G P Q apart
  change Fintype.card V=p+5+Fintype.card Z at order
  have fix : (∑ a : Fin 4,contacts P (F (row m a)))=fourSum (fun r=>contacts P (A r).val) := by
    rw [show (Finset.univ : Finset (Fin 4))={0,1,2,3} by decide]
    simp [fourSum,A,add_assoc]
  rw [fix]
  omega
#print axioms budget
end Erdos556External.C14FanRows

namespace Erdos556External.C14FanClose
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C14RouteData C14DualData C14Separation C14DualKeep ShortExteriorSplice C14FanRows C14TwoCuts
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

variable {V : Type u} [Fintype V] {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 4} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    {m : Fin 7} {F : Fin 6→V}

theorem boundary (b c : Exterior P Q apart) (different : b≠c)
    (strong : 4≤m.val) (data : Support P Q m F)
    (left : F 4=b.val.val) (right : F 5=c.val.val)
    (roof : p≤11) (absent : ¬ExtendsBy P (13-p)) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ i.val+7=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (r s : Fin 4) (center : r=1 ∨ r=2) (other : s=1 ∨ s=2) (ne : r≠s) :
    Boundary Q apart r s {b,c} ∅ (reserve Q apart F m {b,c}) {0,r,3} := by
  classical
  let Z := Exterior P Q apart
  let K : Finset Z := {b,c}
  let S := outer Q apart F m K
  let U := (((S 0∪S 1)∪S 2)∪S 3)
  let rest := reserve Q apart F m K
  have member (z : Z) : z∈U ↔ ∃ a,z∈S a := by
    simp only [U,Finset.mem_union]
    constructor
    · rintro (((h|h)|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      exact ⟨3,h⟩
    rintro ⟨a,h⟩
    fin_cases a
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    exact .inr h
  obtain ⟨e0,e1,e2,e3,_⟩ := row_eq m strong
  have eq (a : Fin 4) (h : a=1 ∨ a=2) : F (row m a)=Q.vertex a := by
    rcases h with rfl|rfl
    · rw [e1,data.one]
    rw [e2,data.two]
  have hit (z : Z) (h : Zone Q apart r K ∅ z) : G.Adj (F (row m r)) z.val.val := by
    rw [eq r center];exact h.1
  have fresh := tag_fresh b c data left right
  have block (z : Z) (h : Zone Q apart r K ∅ z) (a : Fin 4) (ha : a≠r) :
      ¬G.Adj (F (row m a)) z.val.val :=
    C14FanPaths.unique strong data detour r a ha.symm _ z.val.property (fresh z h.2.1) (hit z h)
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton];omega
  · simp [different]
  · intro z h a ha edge
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    have same : a=s := by omega
    subst a
    apply block z h s ne.symm
    rw [eq s other];exact edge.symm
  · intro z h hz
    have mem : z∈S r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit z h,h.2.1⟩
    exact (Finset.mem_sdiff.mp hz).2
      (Finset.mem_union.mpr (.inr ((member z).mpr ⟨r,mem⟩)))
  intro z h w outside _ step
  have free : w∉K := by
    intro hw
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · apply block z h 0 (by omega)
      rw [e0,left];exact step.symm
    apply block z h 3 (by omega)
    rw [e3,right];exact step.symm
  have found : w∈U := by
    by_contra none
    apply outside
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun a=>
      (Finset.mem_union.mp a).elim free none⟩
  obtain ⟨a,ha⟩ := (member w).mp found
  have next : G.Adj (F (row m a)) w.val.val := (Finset.mem_filter.mp ha).2.1
  have same : r=a := by
    by_contra diff
    exact C14FanPaths.across strong data roof absent detour i j gap enter leave
      r a center diff _ _ z.val.property w.val.property (fresh z h.2.1) (fresh w free)
      (hit z h) step next
  subst a
  rw [eq r center] at next
  exact ⟨next,free,Finset.notMem_empty _⟩

theorem close {δ surplus links : Nat}
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 10≤δ) (linksFloor : 7≤links) (reach : 9≤links+surplus)
    (long : 8≤p) (roof : p≤11)
    (network : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (standard : ¬Extends P) (absent : ¬ExtendsBy P (13-p)) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (spread : i.val+6=j.val ∨ (10≤p ∧ i.val+7=j.val))
    (wide : i.val+7=j.val → 8≤links)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (b c : Exterior P Q apart) (different : b≠c)
    (strong : 4≤m.val) (data : Support P Q m F)
    (left : F 4=b.val.val) (right : F 5=c.val.val) : False := by
  have visits := boundary b c different strong data left right roof absent detour i j
    (by omega) enter leave
  have cost := C14FanRows.budget minimum margin b c different strong data left right detour
  obtain ⟨_,_,_,_,price⟩ := row_eq m strong
  refine C14TwoCuts.exclude G minimum stock reach linksFloor long roof network P Q apart standard absent detour
    i j spread wide enter leave m F data {b,c} ∅ ∅ (reserve Q apart F m {b,c}) {0,1,3} {0,2,3}
    (fun z hz x _=>tag_fresh b c data left right z hz x)
    (visits 1 2 (.inl rfl) (.inr rfl) (by decide))
    (visits 2 1 (.inr rfl) (.inl rfl) (by decide)) ?_
  rw [show ({0,1,3} : Finset (Fin 4)).card=3 by decide,
      show ({0,2,3} : Finset (Fin 4)).card=3 by decide,
      Finset.card_empty,price]
  omega
#print axioms boundary
#print axioms close
end Erdos556External.C14FanClose

namespace Erdos556External.C14ThreeDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open C14RouteData C14DualKeep Odd34FanPhysical
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

def leftEnd (m : Fin 7) : Fin 4 := if m=6 then 1 else 0
def rightEnd (m : Fin 7) : Fin 4 := if m=4 then 2 else 3

def meeting (x y a b : Fin 6) : Prop := x=a ∧ y=b ∨ x=b ∧ y=a
instance (x y a b : Fin 6) : Decidable (meeting x y a b) := by unfold meeting;infer_instance

theorem decode : ∀ m : Fin 7,4≤m.val → ∀ x y : Fin 6,adj m x y →
    meeting x y 0 1 ∨ meeting x y 1 2 ∨ meeting x y 2 3 ∨
    meeting x y (Fin.castAdd 2 (leftEnd m)) 4 ∨ meeting x y (Fin.castAdd 2 (leftEnd m)) 5 ∨
    meeting x y (Fin.castAdd 2 (rightEnd m)) 4 ∨ meeting x y (Fin.castAdd 2 (rightEnd m)) 5 := by
  decide +kernel

theorem prepare {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} {Q : Path G.Adj 4} {apart : ∀ i j,P.vertex i≠Q.vertex j}
    (fan : FourRowNonconsecutive.Witnesses
      (fun r (z : Exterior P Q apart)=>G.Adj (Q.vertex r) z.val.val) 2) :
    ∃ m : Fin 7,4≤m.val ∧ Support P Q m (labels (fan.vertices 0) (fan.vertices 1)) := by
  let b := fan.vertices 0
  let c := fan.vertices 1
  have distinct : b≠c := fun same=>(by decide : (0 : Fin 2)≠1) (fan.distinct same)
  let F := labels b c
  have choice : ∃ m : Fin 7,4≤m.val ∧ leftEnd m=fan.first ∧ rightEnd m=fan.last := by
    have gap := fan.gap
    by_cases last : fan.last=2
    · exact ⟨4,by decide,show (0 : Fin 4)=fan.first by omega,last.symm⟩
    by_cases first : fan.first=0
    · exact ⟨5,by decide,first.symm,show (3 : Fin 4)=fan.last by omega⟩
    exact ⟨6,by decide,show (1 : Fin 4)=fan.first by omega,show (3 : Fin 4)=fan.last by omega⟩
  obtain ⟨m,strong,first,last⟩ := choice
  refine ⟨m,strong,?_,fun i x _=>away b c i x,fun _ _ _ _ e=>labels_inj b c distinct e,rfl,rfl,rfl,rfl⟩
  intro x y h
  have core (a : Fin 4) : F (Fin.castAdd 2 a)=Q.vertex a := by
    simp only [F,labels,Fin.append_left]
  have applyEdge (a b : Fin 6) (e : G.Adj (F a) (F b)) (hit : meeting x y a b) :
      G.Adj (F x) (F y) := by
    rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    exact e.symm
  have decoded := decode m strong x y h
  rw [first,last] at decoded
  rcases decoded with h0|h1|h2|h3|h4|h5|h6
  · exact applyEdge 0 1 (Q.step 0) h0
  · exact applyEdge 1 2 (Q.step 1) h1
  · exact applyEdge 2 3 (Q.step 2) h2
  · exact applyEdge (Fin.castAdd 2 fan.first) 4 (by rw [core];exact fan.starts 0) h3
  · exact applyEdge (Fin.castAdd 2 fan.first) 5 (by rw [core];exact fan.starts 1) h4
  · exact applyEdge (Fin.castAdd 2 fan.last) 4 (by rw [core];exact fan.ends 0) h5
  exact applyEdge (Fin.castAdd 2 fan.last) 5 (by rw [core];exact fan.ends 1) h6

theorem extend {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (one : 1≤surplus) (stock : 10≤δ) (credit : 12≤δ+surplus)
    (heavy : 22≤2*δ+surplus) (linksFloor : 7≤links) (reach : 9≤links+surplus)
    (long : 8≤p) (roof : p≤11)
    (network : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (noGrowth : ¬ShortExteriorSplice.ExtendsBy P (13-p))
    (i j : Fin (p+1)) (spread : i.val+6=j.val ∨ (10≤p ∧ i.val+7=j.val))
    (wide : i.val+7=j.val → 8≤links)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j)) :
    OutsideExtension P Q := by
  have standard : ¬Extends P := by
    rintro ⟨d,lo,hi,T,first,last⟩
    exact noGrowth ⟨d,lo,by omega,T,first,last⟩
  by_contra detour
  obtain ⟨fan⟩ := C14Recruit.split G minimum margin linksFloor long stock reach roof P Q apart
    network standard detour noGrowth i j spread wide enter leave
  obtain ⟨m,strong,data⟩ := prepare fan
  have different : fan.vertices 0≠fan.vertices 1 :=
    fun same=>(by decide : (0 : Fin 2)≠1) (fan.distinct same)
  exact C14FanClose.close minimum margin stock linksFloor reach long roof network standard noGrowth
    detour i j spread wide enter leave _ _ different strong data rfl rfl
#print axioms decode
#print axioms prepare
#print axioms extend
end Erdos556External.C14ThreeDetour
