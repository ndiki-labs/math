module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourIncidence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import all Odd42TwoDefectOrders
import all Odd39TripleFanPhysical
import all Odd39FanSwitch
import all Odd39EvenFanGain
import all Odd39SixDetourDense

/-! Christian Hissibini, private. The six-edge detour at surplus 17;
the central row is shared, and four exterior contacts force a missing
pair of detour chords in the second incidence count. -/
namespace Erdos556External.Odd39SixDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "odd43SixIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

private theorem outside_detour_from_order {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (w : Exterior P Q apart) (tag : Fin 8→Option (Fin 7)) (injective : Function.Injective tag)
    (first : tag 0=some 0) (last : tag 7=some 6)
    (chain : ∀ i : Fin 7,G.Adj ((tag i.castSucc).elim w.val.val Q.vertex)
      ((tag i.succ).elim w.val.val Q.vertex)) : OutsideExtension P Q := by
  let label (r : Option (Fin 7)) := r.elim w.val.val Q.vertex
  have distinct : Function.Injective label := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (w.property j (Subtype.ext same.symm)).elim
    | some i =>
      cases b with
      | none => exact (w.property i (Subtype.ext same)).elim
      | some j => exact congrArg some (Q.injective same)
  let R : Path G.Adj (6+1+1) := ⟨label∘tag,distinct.comp injective,chain⟩
  refine ⟨1,by decide,by decide,R,congrArg label first,congrArg label last,?_⟩
  intro i j
  change P.vertex i≠label (tag j)
  cases tag j with
  | none => exact w.val.property i
  | some a => exact apart i a

private def listed (s : List (Option (Fin 7))) (i : Fin 8) : Option (Fin 7) := s[i.val]?.getD none

private theorem left_chords_absent {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart)
    (w0 : G.Adj w.val.val (Q.vertex 0)) (w2 : G.Adj w.val.val (Q.vertex 2))
    (w4 : G.Adj w.val.val (Q.vertex 4)) :
    ¬G.Adj (Q.vertex 1) (Q.vertex 3) ∧ ¬G.Adj (Q.vertex 1) (Q.vertex 5) := by
  constructor
  · intro chord
    apply detour
    let f := listed [some 0,none,some 2,some 1,some 3,some 4,some 5,some 6]
    apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
    intro i
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact w0.symm
    · exact w2
    · exact (Q.step 1).symm
    · exact chord
    · exact Q.step 3
    · exact Q.step 4
    exact Q.step 5
  intro chord
  apply detour
  let f := listed [some 0,none,some 4,some 3,some 2,some 1,some 5,some 6]
  apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
  intro i
  have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact w0.symm
  · exact w4
  · exact (Q.step 3).symm
  · exact (Q.step 2).symm
  · exact (Q.step 1).symm
  · exact chord
  exact Q.step 5

private theorem right_chords_absent {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart)
    (w2 : G.Adj w.val.val (Q.vertex 2)) (w4 : G.Adj w.val.val (Q.vertex 4))
    (w6 : G.Adj w.val.val (Q.vertex 6)) :
    ¬G.Adj (Q.vertex 5) (Q.vertex 3) ∧ ¬G.Adj (Q.vertex 5) (Q.vertex 1) := by
  constructor
  · intro chord
    apply detour
    let f := listed [some 0,some 1,some 2,some 3,some 5,some 4,none,some 6]
    apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
    intro i
    have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Q.step 0
    · exact Q.step 1
    · exact Q.step 2
    · exact chord.symm
    · exact (Q.step 4).symm
    · exact w4.symm
    exact w6
  intro chord
  apply detour
  let f := listed [some 0,some 1,some 5,some 4,some 3,some 2,none,some 6]
  apply outside_detour_from_order G P Q apart w f (by decide +kernel) rfl rfl
  intro i
  have options : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Q.step 0
  · exact chord.symm
  · exact (Q.step 4).symm
  · exact (Q.step 3).symm
  · exact (Q.step 2).symm
  · exact w2.symm
  exact w6

private theorem three_missing {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj (6+1))
    (i j k : Fin 7) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (a : ¬G.Adj (Q.vertex i) (Q.vertex j)) (b : ¬G.Adj (Q.vertex i) (Q.vertex k)) :
    contacts Q (Q.vertex i)≤4 := by
  classical
  let S := (Finset.univ : Finset (Fin 7)).filter (fun z=>G.Adj (Q.vertex i) (Q.vertex z))
  have sub : S⊆(((Finset.univ : Finset (Fin 7)).erase i).erase j).erase k := by
    intro z mem
    have edge := (Finset.mem_filter.mp mem).2
    exact Finset.mem_erase.mpr ⟨fun eq=>b (eq ▸ edge),
      Finset.mem_erase.mpr ⟨fun eq=>a (eq ▸ edge),
        Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ edge),Finset.mem_univ _⟩⟩⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
        ⟨jk.symm,Finset.mem_erase.mpr ⟨ik.symm,Finset.mem_univ _⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at cap
  have card : S.card=contacts Q (Q.vertex i) := (Fintype.card_subtype _).symm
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

private theorem reduction_at_four {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q) (w : Exterior P Q apart)
    (many : 4≤contacts Q w.val.val) :
    contacts Q (Q.vertex 1)≤4 ∧ contacts Q (Q.vertex 5)≤4 := by
  obtain ⟨w0,w2,w4,w6⟩ := four_hits_even G P Q apart detour w many
  obtain ⟨l3,l5⟩ := left_chords_absent G P Q apart detour w w0 w2 w4
  obtain ⟨r3,r1⟩ := right_chords_absent G P Q apart detour w w2 w4 w6
  exact ⟨three_missing G Q 1 3 5 (by decide) (by decide) (by decide) l3 l5,
    three_missing G Q 5 3 1 (by decide) (by decide) (by decide) r3 r1⟩


private theorem sum_seven (f : Fin 7→Nat) :
    (∑ j : Fin 7,f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6 := by
  have stock : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide +kernel
  rw [stock,Finset.sum_insert (by decide : (0 : Fin 7)∉({1,2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (1 : Fin 7)∉({2,3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (2 : Fin 7)∉({3,4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (3 : Fin 7)∉({4,5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (4 : Fin 7)∉({5,6} : Finset (Fin 7))),
    Finset.sum_insert (by decide : (5 : Fin 7)∉({6} : Finset (Fin 7))),Finset.sum_singleton]
  omega

private theorem missing_pair {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj (6+1))
    (dense : 37≤∑ i : Fin 7,contacts Q (Q.vertex i)) :
    ∃ a b c d : Fin 7,a≤b ∧ c≤d ∧ ∀ x y,x≠y →
      ¬(x=a ∧ y=b ∨ x=b ∧ y=a) → ¬(x=c ∧ y=d ∨ x=d ∧ y=c) → G.Adj (Q.vertex x) (Q.vertex y) := by
  classical
  let J : SimpleGraph (Fin 7) := G.comap Q.vertex
  have physical (i : Fin 7) : J.degree i=contacts Q (Q.vertex i) := by
    change (J.neighborSet i).toFinset.card=contacts Q (Q.vertex i)
    rw [Set.toFinset_card]
    let transfer : (J.neighborSet i) ≃ {j : Fin 7 // G.Adj (Q.vertex i) (Q.vertex j)} :=
      ⟨fun j=>⟨j.val,j.property⟩,fun j=>⟨j.val,j.property⟩,fun _=>rfl,fun _=>rfl⟩
    exact Fintype.card_congr transfer
  have lower : 37≤∑ i,J.degree i := by simpa only [physical] using dense
  have total : (∑ i,J.degree i)+(∑ i,Jᶜ.degree i)=42 := by
    rw [←Finset.sum_add_distrib]
    have one (i : Fin 7) : J.degree i+Jᶜ.degree i=6 := by
      have max := J.degree_lt_card_verts i
      rw [J.degree_compl]
      simp only [Fintype.card_fin] at max ⊢
      omega
    simp [one]
  have twice := Jᶜ.sum_degrees_eq_twice_card_edges
  have stock : Jᶜ.edgeFinset.card≤2 := by omega
  have member {x y : Fin 7} (ne : x≠y) (absent : ¬G.Adj (Q.vertex x) (Q.vertex y)) :
      s(x,y) ∈ Jᶜ.edgeFinset := by
    apply mem_edgeFinset.mpr
    exact ⟨ne,absent⟩
  have reverse {x y : Fin 7} (ne : x≠y) (absent : ¬G.Adj (Q.vertex x) (Q.vertex y)) :
      ∃ a b : Fin 7, a<b ∧ ¬G.Adj (Q.vertex a) (Q.vertex b) ∧ s(a,b)=s(x,y) := by
    by_cases before : x<y
    · exact ⟨x,y,before,absent,rfl⟩
    exact ⟨y,x,by omega,fun e=>absent e.symm,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
  by_cases first : ∃ a b : Fin 7,a<b ∧ ¬G.Adj (Q.vertex a) (Q.vertex b)
  · obtain ⟨a,b,ab,first⟩ := first
    by_cases second : ∃ c d : Fin 7,c<d ∧ ¬G.Adj (Q.vertex c) (Q.vertex d) ∧ s(c,d)≠s(a,b)
    · obtain ⟨c,d,cd,second,different⟩ := second
      refine ⟨a,b,c,d,ab.le,cd.le,?_⟩
      intro x y ne avoidA avoidC
      by_contra absent
      have ax : s(x,y)≠s(a,b) := fun eq=>avoidA (Sym2.eq_iff.mp eq)
      have cx : s(x,y)≠s(c,d) := fun eq=>avoidC (Sym2.eq_iff.mp eq)
      have inside : ({s(x,y),s(a,b),s(c,d)} : Finset (Sym2 (Fin 7)))⊆Jᶜ.edgeFinset := by
        intro z hit
        rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hit
        rcases hit with rfl|rfl|rfl
        · exact member ne absent
        · exact member ab.ne first
        exact member cd.ne second
      have count := Finset.card_le_card inside
      rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro ax cx),
        Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using different.symm),
        Finset.card_singleton] at count
      omega
    refine ⟨a,b,a,b,ab.le,ab.le,?_⟩
    intro x y ne free _
    by_contra absent
    obtain ⟨c,d,cd,lost,eq⟩ := reverse ne absent
    exact second ⟨c,d,cd,lost,fun h=>free (Sym2.eq_iff.mp (eq.symm.trans h))⟩
  exact ⟨0,0,0,0,le_rfl,le_rfl,fun x y ne _ _=>Classical.byContradiction fun absent=>by
    obtain ⟨a,b,ab,lost,_⟩ := reverse ne absent
    exact first ⟨a,b,ab,lost⟩⟩

private theorem reorder_nearly_complete {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (dense : 37≤∑ i : Fin 7,contacts Q (Q.vertex i))
    (u v : Fin 7) (order : u<v) (inside : u≠0 ∨ v≠6) (w : Exterior P Q apart)
    (first : G.Adj (Q.vertex u) w.val.val) (last : G.Adj (Q.vertex v) w.val.val) :
    OutsideExtension P Q := by
  obtain ⟨a,b,c,d,ab,cd,all⟩ := missing_pair G Q dense
  obtain ⟨f,inj,fst,lst,each⟩ := Odd42TwoDefectOrders.choose u v order inside ab cd
  apply outside_detour_from_order G P Q apart w f inj fst lst
  intro i
  have step := each i
  have iNe : i.castSucc≠i.succ := fun eq=>by
    have h := congrArg Fin.val eq
    change i.val=i.val+1 at h
    omega
  cases hx : f i.castSucc with
  | none =>
    cases hy : f i.succ with
    | none =>
      exact (iNe (inj (hx.trans hy.symm))).elim
    | some y =>
      have either : y=u ∨ y=v := by
        simpa only [hx,hy,Odd42TwoDefectOrders.allowed] using step
      exact either.elim (fun eq=>eq.symm ▸ first.symm) (fun eq=>eq.symm ▸ last.symm)
  | some x =>
    cases hy : f i.succ with
    | none =>
      have either : x=u ∨ x=v := by
        simpa only [hx,hy,Odd42TwoDefectOrders.allowed] using step
      exact either.elim (fun eq=>eq.symm ▸ first) (fun eq=>eq.symm ▸ last)
    | some y =>
      have xy : x≠y := fun eq=>iNe (inj (hx.trans ((congrArg some eq).trans hy.symm)))
      have free : ¬(x=a ∧ y=b ∨ x=b ∧ y=a) ∧ ¬(x=c ∧ y=d ∨ x=d ∧ y=c) := by
        simpa only [hx,hy,Odd42TwoDefectOrders.allowed] using step
      exact all x y xy free.1 free.2


private theorem reorder_triple {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (M : Finset (Fin 16)) (small : M.card≤3) (center : Odd39TripleFanOrders.fewCentral M)
    (physical : ∀ i j : Fin 7,i≠j → ¬Odd39TripleFanOrders.blocked M i j →
      G.Adj (Q.vertex i) (Q.vertex j))
    (u v : Fin 7) (whereAt : Odd39TripleFanOrders.sameWindow u v)
    (clear : Odd39TripleFanOrders.sideClear M u v) (w : Exterior P Q apart)
    (first : G.Adj (Q.vertex u) w.val.val) (last : G.Adj (Q.vertex v) w.val.val) :
    OutsideExtension P Q := by
  obtain ⟨f,inj,fst,lst,each⟩ := Odd39TripleFanOrders.choose M small center u v whereAt clear
  apply outside_detour_from_order G P Q apart w f inj fst lst
  intro i
  have step := each i
  have iNe : i.castSucc≠i.succ := fun eq=>by
    have h := congrArg Fin.val eq
    change i.val=i.val+1 at h
    omega
  cases hx : f i.castSucc with
  | none =>
    cases hy : f i.succ with
    | none =>
      exact (iNe (inj (hx.trans hy.symm))).elim
    | some y =>
      have either : y=u ∨ y=v := by
        simpa only [hx,hy,Odd39TripleFanOrders.allowed] using step
      exact either.elim (fun eq=>eq.symm ▸ first.symm) (fun eq=>eq.symm ▸ last.symm)
  | some x =>
    cases hy : f i.succ with
    | none =>
      have either : x=u ∨ x=v := by
        simpa only [hx,hy,Odd39TripleFanOrders.allowed] using step
      exact either.elim (fun eq=>eq.symm ▸ first) (fun eq=>eq.symm ▸ last)
    | some y =>
      have xy : x≠y := fun eq=>iNe (inj (hx.trans ((congrArg some eq).trans hy.symm)))
      exact physical x y xy (by simpa only [hx,hy,Odd39TripleFanOrders.allowed] using step)

private theorem recruit_window {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ) (long : 13≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤6,(h=0 ∨ h=3) ∧ Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A (h : Nat) (room : h+3≤6) := firstRows T h room
  let row (h : Nat) (room : h+3≤6) (r : Fin 4) (z : Z) := G.Adj (A h room r).val z.val.val
  let count (h : Nat) (room : h+3≤6) (r : Fin 4) := Fintype.card {z // row h room r z}
  let score (h : Nat) (room : h+3≤6) := fourSum (count h room)
  let u (i : Fin 7) := contacts P (Q.vertex i)
  let v (i : Fin 7) := contacts Q (Q.vertex i)
  have room0 : 0+3≤6 := by decide
  have room3 : 3+3≤6 := by decide
  have disjoint (h : Nat) (room : h+3≤6) (i j : Fin 4)
      (step : i.val+1=j.val) (z : Z) : ¬(row h room i z ∧ row h room j z) :=
    consecutive_disjoint G P Q apart detour h room i j step z
  by_cases left : Fintype.card Z+3<score 0 room0
  · exact ⟨0,room0,Or.inl rfl,FourRowNonconsecutive.recruit (row 0 room0) 2 (by decide) (disjoint 0 room0) left⟩
  by_cases right : Fintype.card Z+3<score 3 room3
  · exact ⟨3,room3,Or.inr rfl,FourRowNonconsecutive.recruit (row 3 room3) 2 (by decide) (disjoint 3 room3) right⟩
  have split (h : Nat) (room : h+3≤6) :
      4*δ≤fourSum (fun i=>contacts P (A h room i).val)+
        fourSum (fun i=>contacts Q (A h room i).val)+score h room := by
    have total := four_split G minimum P Q apart (A h room)
    unfold fourSum at total ⊢
    dsimp only at total ⊢
    rw [exterior_rows G P Q apart (A h room) 0,exterior_rows G P Q apart (A h room) 1,
      exterior_rows G P Q apart (A h room) 2,exterior_rows G P Q apart (A h room) 3] at total
    exact total
  have l := split 0 room0
  have r := split 3 room3
  change 4*δ≤u 0+u 1+u 2+u 3+(v 0+v 1+v 2+v 3)+score 0 room0 at l
  change 4*δ≤u 3+u 4+u 5+u 6+(v 3+v 4+v 5+v 6)+score 3 room3 at r
  have vBound (i : Fin 7) : v i≤6 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have e6 := vBound 6
  have order := split_order G P Q apart
  change Fintype.card V=p+6+2+Fintype.card Z at order
  have middle : 2*u 3≤p+2 := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 3)
    (fun i=>apart i 3)
  have all := contacts_total G P Q apart standard
  change (∑ j : Fin 7,u j)≤p+7 at all
  rw [sum_seven] at all
  have weighted : 41≤(∑ i : Fin 7,v i)+v 3 := by
    rw [sum_seven]
    omega
  by_cases rich : 37≤∑ i : Fin 7,contacts Q (Q.vertex i)
  · exact (Odd39SixDetourDense.impossible G minimum margin long P Q apart standard
      (fun i j ordered inside z adj=>detour
        (reorder_nearly_complete G P Q apart rich i j ordered inside z adj.1 adj.2))).elim
  have atMost : (∑ i : Fin 7,v i)≤36 := by exact Nat.le_of_lt_succ (Nat.lt_of_not_ge rich)
  obtain ⟨e,parity⟩ := Odd39TripleFanPhysical.total_even G Q
  change (∑ i : Fin 7,v i)=2*e at parity
  have count : 36≤∑ i : Fin 7,v i := by omega
  have center : 5≤v 3 := by omega
  obtain ⟨M,small,central,chosen,physical⟩ := Odd39TripleFanPhysical.ready G Q count center
  have explicit := sum_seven v
  have lMany : Fintype.card Z<score 0 room0 := by omega
  have rMany : Fintype.card Z<score 3 room3 := by omega
  have conclude (h : Nat) (room : h+3≤6) (side : h=0 ∨ h=3)
      (valid : if h=0 then
        ¬(Odd39TripleFanOrders.blocked M 1 3 ∧ Odd39TripleFanOrders.blocked M 1 4 ∧
          Odd39TripleFanOrders.blocked M 1 5)
        else ¬(Odd39TripleFanOrders.blocked M 1 5 ∧ Odd39TripleFanOrders.blocked M 2 5 ∧
          Odd39TripleFanOrders.blocked M 3 5))
      (many : Fintype.card Z<score h room) : False := by
    obtain ⟨fan⟩ := FourRowNonconsecutive.recruit (row h room) 1 (by decide) (disjoint h room)
      (show Fintype.card Z+3*(1-1)<score h room by omega)
    let a : Fin 7 := ⟨h+fan.first.val,by have := fan.first.isLt;omega⟩
    let b : Fin 7 := ⟨h+fan.last.val,by have := fan.last.isLt;omega⟩
    have window : Odd39TripleFanOrders.sameWindow a b := by
      have start := fan.first.isLt
      have finish := fan.last.isLt
      have gap := fan.gap
      have positions : (fan.first.val=0 ∧ fan.last.val=2) ∨
          (fan.first.val=0 ∧ fan.last.val=3) ∨ (fan.first.val=1 ∧ fan.last.val=3) := by omega
      unfold Odd39TripleFanOrders.sameWindow
      rcases side with h0|h3 <;> rcases positions with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
      · exact Or.inl ⟨Fin.ext (by change h+fan.first.val=0;omega),
          Fin.ext (by change h+fan.last.val=2;omega)⟩
      · exact Or.inr (Or.inl ⟨Fin.ext (by change h+fan.first.val=0;omega),
          Fin.ext (by change h+fan.last.val=3;omega)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext (by change h+fan.first.val=1;omega),
          Fin.ext (by change h+fan.last.val=3;omega)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by change h+fan.first.val=3;omega),
          Fin.ext (by change h+fan.last.val=5;omega)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by change h+fan.first.val=3;omega),
          Fin.ext (by change h+fan.last.val=6;omega)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨Fin.ext (by change h+fan.first.val=4;omega),
          Fin.ext (by change h+fan.last.val=6;omega)⟩)))))
    have clear : Odd39TripleFanOrders.sideClear M a b := by
      constructor
      · rintro ⟨ua,vb⟩
        have hZero : h=0 := by
          have az := congrArg Fin.val ua
          change h+fan.first.val=0 at az
          omega
        rwa [ite_eq_left hZero] at valid
      rintro ⟨ua,vb⟩
      have nonzero : h≠0 := by
        have bz := congrArg Fin.val vb
        change h+fan.last.val=6 at bz
        have := fan.last.isLt
        omega
      rwa [ite_eq_right nonzero] at valid
    exact detour (reorder_triple G P Q apart M small central physical a b window clear (fan.vertices 0)
      (fan.starts 0) (fan.ends 0))
  rcases chosen with lGood|rGood
  · exact (conclude 0 room0 (Or.inl rfl) lGood lMany).elim
  exact (conclude 3 room3 (Or.inr rfl) rGood rMany).elim

private theorem contact_complete {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (i j : Fin 7) (ne : i≠j)
    (all : contacts Q (Q.vertex i)=6) :
    G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  by_contra absent
  let S := (Finset.univ : Finset (Fin 7)).filter (fun z=>G.Adj (Q.vertex i) (Q.vertex z))
  have subset : S⊆((Finset.univ : Finset (Fin 7)).erase i).erase j := by
    intro z hit
    have edge := (Finset.mem_filter.mp hit).2
    exact Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ edge),
      Finset.mem_erase.mpr ⟨fun eq=>G.irrefl (eq ▸ edge),Finset.mem_univ _⟩⟩
  have count := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at count
  have exactSize : S.card=contacts Q (Q.vertex i) := (Fintype.card_subtype _).symm
  omega

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+16≤4*δ) (long : 13≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (6+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 6
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,whereAt,⟨fan⟩⟩ := recruit_window G minimum margin long P Q apart noStandard noDetour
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
      have bound := (odd43SixIncidence% Erdos556External.TwoPathExtension.family_budget)
        (fun _ _ (edge : G.Adj _ _)=>edge.symm) P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard (fun r=>(B r).val) w injective
        (fun r=>congrArg Subtype.val (physical r))
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤8 at sparseB
    change 2*contacts Q c.val.val≤8 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    have fullyEven (w : Exterior P Q apart) (high : 4≤contacts Q w.val.val) :
        ∀ i : Fin 7,i.val%2=0 → G.Adj (Q.vertex i) w.val.val := by
      obtain ⟨e0,e2,e4,e6⟩ := four_hits_even G P Q apart noDetour w high
      intro i even
      have cases : i=0 ∨ i=2 ∨ i=4 ∨ i=6 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> symm <;> assumption
    have noConsecutive (w : Exterior P Q apart) (i j : Fin 7) (step : i.val+1=j.val)
        (first : G.Adj (Q.vertex i) w.val.val) :
        ¬G.Adj (Q.vertex j) w.val.val := by
      intro last
      apply noLift
      exact CommonNeighborExtension.consecutive symmetric T w.val w.property i j step first.symm last.symm
    have lowerCenters (w : Exterior P Q apart) (high : 4≤contacts Q w.val.val) :
        contacts Q (Q.vertex one)+contacts Q (Q.vertex two)≤10 := by
      have reduction := reduction_at_four G P Q apart noDetour w high
      rcases whereAt with eq|eq
      · have index : one=1 := by apply Fin.ext; change h+1=1; omega
        rw [index]
        omega
      · have index : two=5 := by apply Fin.ext; change h+2=5; omega
        rw [index]
        omega
    have qBoundB : fourSum (fun r=>contacts Q (B r).val)≤17 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤17
      by_cases hb : 4≤contacts Q b.val.val
      · by_cases hc : 4≤contacts Q c.val.val
        · exfalso
          have eb := fullyEven b hb
          have ec := fullyEven c hc
          have l := left_chords_absent G P Q apart noDetour b (eb 0 rfl).symm (eb 2 rfl).symm (eb 4 rfl).symm
          have r := right_chords_absent G P Q apart noDetour b (eb 2 rfl).symm (eb 4 rfl).symm (eb 6 rfl).symm
          have v1 := (reduction_at_four G P Q apart noDetour b hb).1
          have v3 := three_missing G Q 3 1 5 (by decide) (by decide) (by decide)
            (fun e=>l.1 e.symm) (fun e=>r.1 e.symm)
          have bc : b≠c := fun eq=>distinct (congrArg Subtype.val eq)
          exact Odd39EvenFanGain.exclude G minimum margin P Q apart noStandard noDetour b c bc eb ec
            v1 v3 (by omega) (by omega)
            (noConsecutive b 0 1 rfl (eb 0 rfl)) (noConsecutive c 0 1 rfl (ec 0 rfl))
            (noConsecutive b 2 3 rfl (eb 2 rfl)) (noConsecutive c 2 3 rfl (ec 2 rfl))
        have drop := lowerCenters b hb
        omega
      by_cases hc : 4≤contacts Q c.val.val
      · have drop := lowerCenters c hc
        omega
      by_contra! heavy
      have fullOne : contacts Q (Q.vertex one)=6 := by omega
      have fullTwo : contacts Q (Q.vertex two)=6 := by omega
      have full : Odd39FanSwitch.centers Q h := by
        intro i j ne hit
        rcases hit with rowOne|rowTwo
        · have same : i=one := Fin.ext rowOne
          exact contact_complete G Q i j ne (same.symm ▸ fullOne)
        have same : i=two := Fin.ext rowTwo
        exact contact_complete G Q i j ne (same.symm ▸ fullTwo)
      exact noDetour (Odd39FanSwitch.single G P Q apart h whereAt full fan.first fan.last
        fan.gap b
        (fun i same=>by
          have eq : i=⟨h+fan.first.val,by have := fan.first.isLt;omega⟩ := Fin.ext same
          rw [eq]
          exact fan.starts 0)
        (fun i same=>by
          have eq : i=⟨h+fan.last.val,by have := fan.last.isLt;omega⟩ := Fin.ext same
          rw [eq]
          exact fan.ends 0))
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
      unfold fourSum at budgetB qBoundB
      dsimp only at budgetB qBoundB
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#check extend
#print axioms extend
end Erdos556External.Odd39SixDetour
