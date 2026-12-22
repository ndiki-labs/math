module
public meta import Lean.PrivateName
import all Odd34FanPhysical
import all C32DetachedRowCharge
import all C14DualKeep
import all C24Q3CoveredCut
import all Even20Q3NoFansCut6
import all Even22ThreeDetourSplit10
import all Odd36CrossCharge
import all OddWindowChord
import all Odd33NearCliqueBudget
import all C38ThreeNoFans
import all OddDiagonalGapBudget
import all Odd29Q3SingleBudget
import all C36CliqueAnchor
import all Even20ThreeCliqueSaturation
import all C32Q3BareKeep
import all Erdos556External.Even47DetourIncidence
namespace Erdos556External.C14ThreeCenter
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u

theorem pair {V : Type u} {G : SimpleGraph V} (x y : V) (e : G.Adj x y) :
    ∃ T : Path G.Adj 2,T.vertex 0=x ∧ T.vertex 1=y := by
  let T : Path G.Adj 2 :=
    ⟨(fun s=>if s=0 then x else y),by intro a b eq;fin_cases a <;> fin_cases b <;>
      first | rfl | exact (G.ne_of_adj e eq).elim | exact (G.ne_of_adj e.symm eq).elim,
     by intro k;fin_cases k;exact e⟩
  exact ⟨T,rfl,rfl⟩

private theorem near {V : Type u} {p : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (standard : ¬Extends P)
    (x y : V) (clear : ∀ i,P.vertex i≠x) (away : ∀ i,P.vertex i≠y) (e : G.Adj x y)
    (a b : Fin (p+1)) (left : G.Adj (P.vertex a) x) (right : G.Adj y (P.vertex b))
    (lo : a.val<b.val) (hi : b.val≤a.val+2) : False := by
  obtain ⟨T,h0,h1⟩ := pair x y e
  have clean (s : Fin (p+1)) (r : Fin 2) : P.vertex s≠T.vertex r := by
    fin_cases r
    · change P.vertex s≠T.vertex 0;rw [h0];exact clear s
    change P.vertex s≠T.vertex 1;rw [h1];exact away s
  exact standard (bridge_detour P (r:=1) T clean a b lo (by omega) (by omega) (by change G.Adj _ (T.vertex 0); rwa [h0])
    (by change G.Adj (T.vertex 1) _; rwa [h1]))

private theorem tri {V : Type u} {p : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (standard : ¬Extends P)
    (x y z : V) (clear : ∀ i,P.vertex i≠x) (away : ∀ i,P.vertex i≠y) (off : ∀ i,P.vertex i≠z)
    (xy : x≠y) (xz : G.Adj x z) (zy : G.Adj z y)
    (a b : Fin (p+1)) (left : G.Adj (P.vertex a) x) (right : G.Adj y (P.vertex b))
    (lo : a.val+2≤b.val) (hi : b.val≤a.val+3) : False := by
  let T : Path G.Adj 3 :=
    ⟨(fun s=>if s=0 then x else if s=1 then z else y),by intro s t eq;fin_cases s <;> fin_cases t <;>
      first | rfl | exact (xy eq).elim | exact (Ne.symm xy eq).elim |
        exact (G.ne_of_adj xz eq).elim | exact (G.ne_of_adj xz.symm eq).elim |
        exact (G.ne_of_adj zy eq).elim | exact (G.ne_of_adj zy.symm eq).elim,
     by intro k;fin_cases k;exact xz;exact zy⟩
  have clean (s : Fin (p+1)) (r : Fin 3) : P.vertex s≠T.vertex r := by
    fin_cases r
    · exact clear s
    · exact off s
    exact away s
  exact standard (bridge_detour P (r:=2) T clean a b (by omega) (by omega) (by omega) left right)


def gap (x y : Nat) := x-y+(y-x)
def possible (second both : Bool) (i j t : Nat) :=
  let d:=gap i t
  let e:=gap j t
  ¬((if second then (2≤d ∧ d≤3) ∨ (both=true ∧ 1≤d ∧ d≤2) else 1≤d ∧ d≤2) ∨
    (if second then 1≤e ∧ e≤2 else (2≤e ∧ e≤3) ∨ (both=true ∧ 1≤e ∧ e≤2)))
instance (x y : Bool) (i j t : Nat) : Decidable (possible x y i j t) := by unfold possible;infer_instance

def codes (k : Nat) : List Nat :=
  match k with
  | 0 => [0, 9, 9, 9, 9, 1, 1, 2, 9, 9, 3, 3]
  | 1 => [9, 0, 9, 9, 9, 9, 1, 1, 2, 9, 9, 3]
  | 2 => [9, 9, 0, 9, 9, 9, 9, 1, 1, 2, 9, 9]
  | 3 => [0, 9, 9, 1, 9, 9, 9, 9, 2, 2, 3, 9]
  | 4 => [0, 0, 9, 9, 1, 9, 9, 9, 9, 2, 2, 3]
  | 5 => [0, 0, 1, 9, 9, 2, 9, 9, 9, 9, 3, 3]
  | 8 => [0, 9, 9, 1, 9, 9, 2, 2, 3, 9, 9, 4]
  | 9 => [9, 0, 9, 9, 1, 9, 9, 2, 2, 3, 9, 9]
  | 10 => [9, 9, 0, 9, 9, 1, 9, 9, 2, 2, 3, 9]
  | 11 => [0, 9, 9, 1, 9, 9, 2, 9, 9, 3, 3, 4]
  | 12 => [0, 0, 9, 9, 1, 9, 9, 2, 9, 9, 3, 3]
  | 16 => [0, 9, 9, 9, 9, 9, 1, 9, 9, 9, 2, 2]
  | 17 => [9, 0, 9, 9, 9, 9, 9, 1, 9, 9, 9, 2]
  | 18 => [9, 9, 0, 9, 9, 9, 9, 9, 1, 9, 9, 9]
  | 19 => [0, 9, 9, 1, 9, 9, 9, 9, 9, 2, 9, 9]
  | 20 => [0, 0, 9, 9, 1, 9, 9, 9, 9, 9, 2, 9]
  | 21 => [0, 0, 1, 9, 9, 2, 9, 9, 9, 9, 9, 3]
  | 24 => [0, 9, 9, 1, 9, 9, 9, 2, 9, 9, 9, 3]
  | 25 => [9, 0, 9, 9, 1, 9, 9, 9, 2, 9, 9, 9]
  | 26 => [9, 9, 0, 9, 9, 1, 9, 9, 9, 2, 9, 9]
  | 27 => [0, 9, 9, 1, 9, 9, 2, 9, 9, 9, 3, 9]
  | 28 => [0, 0, 9, 9, 1, 9, 9, 2, 9, 9, 9, 3]
  | 32 => [0, 0, 9, 9, 9, 9, 1, 9, 9, 2, 2, 3]
  | 33 => [0, 0, 1, 9, 9, 9, 9, 2, 9, 9, 3, 3]
  | 34 => [9, 0, 0, 1, 9, 9, 9, 9, 2, 9, 9, 3]
  | 35 => [9, 9, 0, 0, 1, 9, 9, 9, 9, 2, 9, 9]
  | 36 => [0, 9, 9, 1, 1, 2, 9, 9, 9, 9, 3, 9]
  | 37 => [0, 0, 9, 9, 1, 1, 2, 9, 9, 9, 9, 3]
  | 40 => [0, 0, 9, 9, 1, 9, 9, 2, 9, 9, 3, 3]
  | 41 => [0, 0, 1, 9, 9, 2, 9, 9, 3, 9, 9, 4]
  | 42 => [9, 0, 0, 1, 9, 9, 2, 9, 9, 3, 9, 9]
  | 43 => [9, 9, 0, 0, 1, 9, 9, 2, 9, 9, 3, 9]
  | 44 => [0, 9, 9, 1, 1, 2, 9, 9, 3, 9, 9, 4]
  | 48 => [0, 9, 9, 9, 9, 9, 1, 9, 9, 2, 2, 3]
  | 49 => [9, 0, 9, 9, 9, 9, 9, 1, 9, 9, 2, 2]
  | 50 => [9, 9, 0, 9, 9, 9, 9, 9, 1, 9, 9, 2]
  | 51 => [9, 9, 9, 0, 9, 9, 9, 9, 9, 1, 9, 9]
  | 52 => [0, 9, 9, 9, 1, 9, 9, 9, 9, 9, 2, 9]
  | 53 => [0, 0, 9, 9, 9, 1, 9, 9, 9, 9, 9, 2]
  | 56 => [0, 9, 9, 9, 1, 9, 9, 2, 9, 9, 3, 3]
  | 57 => [9, 0, 9, 9, 9, 1, 9, 9, 2, 9, 9, 3]
  | 58 => [9, 9, 0, 9, 9, 9, 1, 9, 9, 2, 9, 9]
  | 59 => [9, 9, 9, 0, 9, 9, 9, 1, 9, 9, 2, 9]
  | 60 => [0, 9, 9, 9, 1, 9, 9, 9, 2, 9, 9, 3]

  | _ => []
def bound (both : Bool) := if both then 4 else 5
def code (x y : Bool) (i j t : Nat) :=
  ((codes (x.toNat*32+y.toNat*16+(j-i-6)*8+i))[t]?).getD 9
private theorem good : ∀ x y : Bool,∀ i : Fin 6,∀ j : Fin 12,(i.val+6=j.val ∨ i.val+7=j.val) →
    ∀ t : Fin 12,possible x y i.val j.val t.val →
      code x y i.val j.val t.val<bound y ∧
      ∀ r : Fin 12,code x y i.val j.val r.val=code x y i.val j.val t.val → gap r.val t.val≤1 := by
  decide +kernel

private theorem cost {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (standard : ¬Extends P) (roof : p≤11)
    (x : V) (clear : ∀ i,P.vertex i≠x)
    (i j : Fin (p+1)) (sep : i.val+6=j.val ∨ i.val+7=j.val)
    (second both : Bool) (ok : ∀ t,G.Adj x (P.vertex t) → possible second both i.val j.val t.val) :
    contacts P x≤bound both := by
  classical
  let C := {i : Fin (p+1) // G.Adj x (P.vertex i)}
  have cert (a : C) := good second both ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ sep
    ⟨a.val.val,by omega⟩ (ok _ a.property)
  let enc (a : C) : Fin (bound both) := ⟨code second both i.val j.val a.val.val,(cert a).1⟩
  have noStep (a b : C) (next : a.val.val+1=b.val.val) : False := by
    let T : Path G.Adj 1 := ⟨fun _=>x,fun _ _ _=>Subsingleton.elim _ _,fun k=>Fin.elim0 k⟩
    exact standard (bridge_detour P (r:=0) T (fun s _=>clear s) a.val b.val
      (by omega) (by omega) (by omega) a.property.symm b.property)
  have once : Function.Injective enc := by
    intro a b eq
    have close : gap a.val.val b.val.val≤1 := (cert b).2 ⟨a.val.val,by omega⟩ (congrArg Fin.val eq)
    have left : a.val.val+1≠b.val.val := noStep a b
    have right : b.val.val+1≠a.val.val := noStep b a
    unfold gap at close
    exact Subtype.ext (Fin.ext (by omega))
  exact (Fintype.card_le_of_injective enc once).trans_eq (Fintype.card_fin _)

private theorem without_one {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4)
    (i j : Fin 4) (different : i≠j) (missing : ¬G.Adj (Q.vertex i) (Q.vertex j)) :
    contacts Q (Q.vertex i)≤2 := by
  classical
  let N : Finset (Fin 4) := Finset.univ.filter (fun k=>G.Adj (Q.vertex i) (Q.vertex k))
  have cap : N⊆Finset.univ \ ({i,j} : Finset (Fin 4)) := by
    intro k member
    have e := (Finset.mem_filter.mp member).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro mem
    rcases Finset.mem_insert.mp mem with rfl|eq
    · exact G.irrefl e
    have same := Finset.mem_singleton.mp eq
    subst k
    exact missing e
  have bound := Finset.card_le_card cap
  have cardN : N.card=contacts Q (Q.vertex i) := by
    exact (Fintype.card_of_subtype N (fun k=>Finset.mem_filter.trans (by simp))).symm
  rw [cardN,Finset.card_sdiff_of_subset (Finset.subset_univ _)] at bound
  simpa [different] using bound


theorem enough {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (roof : p≤11)
    (i j : Fin (p+1)) (sep : i.val+6=j.val ∨ i.val+7=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (r : Fin 4) (central : r=1 ∨ r=2) :
    contacts P (Q.vertex r)+contacts Q (Q.vertex r)≤7 := by
  have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have qCap : contacts Q (Q.vertex r)≤3 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q r
  have single (a b : Fin 4) (e : G.Adj (Q.vertex a) (Q.vertex b))
      (s t : Fin (p+1)) (left : G.Adj (Q.vertex a) (P.vertex s)) (right : G.Adj (Q.vertex b) (P.vertex t)) :
      ¬(1≤gap s.val t.val ∧ gap s.val t.val≤2) := by
    unfold gap;intro d
    by_cases order : s.val<t.val
    · exact near P standard _ _ (fun i=>apart i a) (fun i=>apart i b) e s t left.symm right order (by omega)
    exact near P standard _ _ (fun i=>apart i b) (fun i=>apart i a) e.symm t s right.symm left (by omega) (by omega)
  have double (a b c : Fin 4) (ne : a≠b) (first : G.Adj (Q.vertex a) (Q.vertex c))
      (second : G.Adj (Q.vertex c) (Q.vertex b))
      (s t : Fin (p+1)) (left : G.Adj (Q.vertex a) (P.vertex s)) (right : G.Adj (Q.vertex b) (P.vertex t)) :
      ¬(2≤gap s.val t.val ∧ gap s.val t.val≤3) := by
    unfold gap;intro d
    have distinct := Q.injective.ne ne
    by_cases order : s.val<t.val
    · exact tri P standard _ _ _ (fun i=>apart i a) (fun i=>apart i b) (fun i=>apart i c)
        distinct first second s t left.symm right (by omega) (by omega)
    exact tri P standard _ _ _ (fun i=>apart i b) (fun i=>apart i a) (fun i=>apart i c)
      distinct.symm second.symm first.symm t s right.symm left (by omega) (by omega)
  rcases central with rfl|rfl
  · by_cases h : G.Adj (Q.vertex 3) (Q.vertex 1)
    · have pay : contacts P (Q.vertex 1)≤4 := by
        apply cost G P standard roof _ (fun i=>apart i 1) i j sep false true
        intro t hit
        exact fun bad=>bad.elim (single _ _ e01 _ _ enter.symm hit)
          (fun b=>b.elim (double _ _ _ (by decide) e23.symm e12.symm _ _ leave hit)
            (fun c=>single _ _ h _ _ leave hit c.2))
      omega
    have low := without_one G Q 1 3 (by decide) (fun e=>h e.symm)
    have pay : contacts P (Q.vertex 1)≤5 := by
      apply cost G P standard roof _ (fun i=>apart i 1) i j sep false false
      intro t hit
      exact fun bad=>bad.elim (single _ _ e01 _ _ enter.symm hit)
        (fun b=>b.elim (double _ _ _ (by decide) e23.symm e12.symm _ _ leave hit)
          (fun c=>Bool.noConfusion c.1))
    omega
  by_cases h : G.Adj (Q.vertex 0) (Q.vertex 2)
  · have pay : contacts P (Q.vertex 2)≤4 := by
      apply cost G P standard roof _ (fun i=>apart i 2) i j sep true true
      intro t hit
      exact fun bad=>bad.elim
        (fun b=>b.elim (double _ _ _ (by decide) e01 e12 _ _ enter.symm hit)
          (fun c=>single _ _ h _ _ enter.symm hit c.2))
        (single _ _ e23.symm _ _ leave hit)
    omega
  have low := without_one G Q 2 0 (by decide) (fun e=>h e.symm)
  have pay : contacts P (Q.vertex 2)≤5 := by
    apply cost G P standard roof _ (fun i=>apart i 2) i j sep true false
    intro t hit
    exact fun bad=>bad.elim
      (fun b=>b.elim (double _ _ _ (by decide) e01 e12 _ _ enter.symm hit)
        (fun c=>Bool.noConfusion c.1))
      (single _ _ e23.symm _ _ leave hit)
  omega

#print axioms enough
end Erdos556External.C14ThreeCenter
namespace Erdos556External.C14Separation
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C14RouteData C14DualData ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
universe u

abbrev Zone {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (r : Fin 4) (K B : Finset (Exterior P Q apart)) (z : Exterior P Q apart) :=
  G.Adj (Q.vertex r) z.val.val ∧ z∉K ∧ z∉B

noncomputable def touch {V : Type u} [Fintype V] {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (r : Fin 4) (K B rest : Finset (Exterior P Q apart)) :=
  rest.filter (fun w=>∃ z,Zone Q apart r K B z ∧ G.Adj z.val.val w.val.val)

theorem cut {V : Type u} [Fintype V] {p δ links : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (minimum : ∀ x,δ≤degree G.Adj x) (floor : 10≤δ)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (r s : Fin 4) (enough : contacts P (Q.vertex r)+contacts Q (Q.vertex r)≤7)
    (dropped : Finset (Fin 4)) (other : s∉dropped)
    (K B rest : Finset (Exterior P Q apart)) (tiny : K.card+B.card≤2)
    (keep : Finset (Fin (p+1)))
    (safe : ∀ t∈keep,∀ z,Zone Q apart r K B z → ¬G.Adj z.val.val (P.vertex t))
    (clearQ : ∀ z,Zone Q apart r K B z → ∀ a : Fin 4,a∉dropped → ¬G.Adj z.val.val (Q.vertex a))
    (off : ∀ z,Zone Q apart r K B z → z∉rest)
    (ext : ∀ z,Zone Q apart r K B z → ∀ w : Exterior P Q apart,w∉rest → w∉B →
      G.Adj z.val.val w.val.val → Zone Q apart r K B w) :
    links+keep.card≤p+1+dropped.card+B.card+(touch Q apart r K B rest).card := by
  classical
  by_contra! few
  let Z := Exterior P Q apart
  let removed := B ∪ touch Q apart r K B rest
  let v (z : Z) := z.val.val
  let removedPath := (Finset.univ \ keep).map ⟨P.vertex,P.injective⟩
  let cutSet := (removedPath ∪ dropped.image Q.vertex) ∪ removed.image v
  have small : (cutSet : Set V).ncard<links := by
    rw [Set.ncard_coe_finset]
    have size : removedPath.card+keep.card=p+1 := by
      dsimp only [removedPath]
      rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
      have room := (Finset.card_le_univ keep).trans_eq (Fintype.card_fin _)
      omega
    have h1 := Finset.card_union_le removedPath (dropped.image Q.vertex)
    have h2 := Finset.card_union_le (removedPath ∪ dropped.image Q.vertex) (removed.image v)
    have h3 := Finset.card_union_le B (touch Q apart r K B rest)
    have h4 : (dropped.image Q.vertex).card≤dropped.card := Finset.card_image_le
    have h5 : (removed.image v).card≤removed.card := Finset.card_image_le
    change removed.card≤_ at h3
    change cutSet.card≤_ at h2
    omega
  let D : Set V := cutSet
  let Left (x : ↥Dᶜ) := ∃ z : Z,z.val.val=x.val ∧ Zone Q apart r K B z
  have step (x y : ↥Dᶜ) (edge : (G.induce Dᶜ).Adj x y) (left : Left x) : Left y := by
    obtain ⟨a,ax,inside⟩ := left
    have freshQ (t : Fin 4) : Q.vertex t≠y.val := by
      intro equal
      by_cases mem : t∈dropped
      · exact y.property (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
          (.inr (Finset.mem_image.mpr ⟨t,mem,equal⟩)))))
      apply clearQ a inside t mem
      rw [ax,equal]
      exact edge
    have freshP (t : Fin (p+1)) : P.vertex t≠y.val := by
      intro equal
      by_cases mem : t∈keep
      · apply safe t mem a inside;rw [ax,equal];exact edge
      apply y.property
      exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
        (Finset.mem_map.mpr ⟨t,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,mem⟩,equal⟩))))
    let b : Z := ⟨⟨y.val,freshP⟩,fun t eq=>freshQ t (congrArg Subtype.val eq)⟩
    have adj : G.Adj a.val.val b.val.val := by rw [ax];exact edge
    have remains : b∉removed := fun h=>y.property (Finset.mem_union.mpr
      (.inr (Finset.mem_image.mpr ⟨b,h,rfl⟩)))
    have quiet : b∉rest := fun h=>remains (Finset.mem_union.mpr
      (.inr (Finset.mem_filter.mpr ⟨h,a,inside,adj⟩)))
    exact ⟨b,rfl,ext a inside b quiet (fun h=>remains (Finset.mem_union.mpr (.inl h))) adj⟩
  let core : Outside P := ⟨Q.vertex r,fun i=>apart i r⟩
  have delta := minimum (Q.vertex r)
  rw [ShortWindowDetours.two_path_degree_split G P Q apart core,
    exterior_rows G P Q apart (fun _=>core) 0] at delta
  let A := (Finset.univ : Finset Z).filter (fun z=>G.Adj (Q.vertex r) z.val.val)
  change δ≤contacts P (Q.vertex r)+contacts Q (Q.vertex r)+
    Fintype.card {z : Z // G.Adj (Q.vertex r) z.val.val} at delta
  rw [show Fintype.card {z : Z // G.Adj (Q.vertex r) z.val.val}=A.card from Fintype.card_subtype _] at delta
  have has : ∃ a : Z,Zone Q apart r K B a := by
    by_contra! no
    have sub : A⊆K ∪ B := by
      intro z hz
      by_contra h
      exact no z ⟨(Finset.mem_filter.mp hz).2,
        fun t=>h (Finset.mem_union.mpr (.inl t)),fun t=>h (Finset.mem_union.mpr (.inr t))⟩
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le K B)
    omega
  obtain ⟨a,inside⟩ := has
  have notCutA : a.val.val∉D := by
    change a.val.val∉cutSet
    intro h
    rcases Finset.mem_union.mp h with onPQ|onZ
    · rcases Finset.mem_union.mp onPQ with onP|onQ
      · obtain ⟨t,_,eq⟩ := Finset.mem_map.mp onP
        exact a.val.property t eq
      obtain ⟨t,_,eq⟩ := Finset.mem_image.mp onQ
      exact a.property t (Subtype.ext eq)
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp onZ
    have same : z=a := Subtype.ext (Subtype.ext eq)
    subst z
    rcases Finset.mem_union.mp hz with bad|hit
    · exact inside.2.2 bad
    exact off a inside (Finset.mem_filter.mp hit).1
  have notCutQ : Q.vertex s∉D := by
    change Q.vertex s∉cutSet
    intro h
    rcases Finset.mem_union.mp h with onPQ|onZ
    · rcases Finset.mem_union.mp onPQ with onP|onQ
      · obtain ⟨t,_,eq⟩ := Finset.mem_map.mp onP
        exact apart t s eq
      obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp onQ
      exact other ((Q.injective eq) ▸ ht)
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp onZ
    exact z.property s (Subtype.ext eq.symm)
  let x : ↥Dᶜ := ⟨a.val.val,notCutA⟩
  let y : ↥Dᶜ := ⟨Q.vertex s,notCutQ⟩
  obtain ⟨walk⟩ := (connected D small).preconnected x y
  have stays {x y : ↥Dᶜ} (route : (G.induce Dᶜ).Walk x y) : Left x → Left y := by
    induction route with
    | nil => exact id
    | @cons a b c e suffix ih => exact fun h=>ih (step a b e h)
  obtain ⟨z,hit,_⟩ := stays walk ⟨a,rfl,inside⟩
  exact z.property s (Subtype.ext hit.symm)
#print axioms cut

theorem distinct {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (roof : p≤11) (absent : ¬ExtendsBy P (13-p)) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ i.val+7=j.val)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (K A B rest : Finset (Exterior P Q apart)) :
    Disjoint (touch Q apart 1 K A rest) (touch Q apart 2 K B rest) := by
  apply Finset.disjoint_left.mpr
  intro w first second
  obtain ⟨_,a,ha,aw⟩ := Finset.mem_filter.mp first
  obtain ⟨_,b,hb,bw⟩ := Finset.mem_filter.mp second
  have same : a.val.val≠b.val.val := by
    intro eq
    have right := hb.1
    rw [←eq] at right
    exact consecutive_disjoint G P Q apart detour 0 (by decide) 1 2 (by decide)
      a ⟨ha.1,right⟩
  let Z := Exterior P Q apart
  let U (t : Fin 3) : Z := if t=0 then a else if t=1 then w else b
  let label := Fin.append Q.vertex (fun t : Fin 3=>(U t).val.val)
  have once : Function.Injective label := by
    intro x y
    refine Fin.addCases (m:=4) (n:=3) ?_ ?_ x
    · intro r
      refine Fin.addCases (m:=4) (n:=3) ?_ ?_ y
      · intro s eq
        simp only [label,Fin.append_left] at eq
        exact congrArg (Fin.castAdd 3) (Q.injective eq)
      intro s eq
      simp only [label,Fin.append_left,Fin.append_right] at eq
      exact ((U s).property r (Subtype.ext eq)).elim
    intro r
    refine Fin.addCases (m:=4) (n:=3) ?_ ?_ y
    · intro s eq
      simp only [label,Fin.append_left,Fin.append_right] at eq
      exact ((U r).property s (Subtype.ext eq.symm)).elim
    intro s eq
    simp only [label,Fin.append_right] at eq
    fin_cases r <;> fin_cases s <;> (first | rfl | exact (same eq).elim | exact (same eq.symm).elim | exact (G.ne_of_adj aw eq).elim | exact (G.ne_of_adj aw eq.symm).elim | exact (G.ne_of_adj bw eq).elim | exact (G.ne_of_adj bw eq.symm).elim)
  have clear (s : Fin (p+1)) (t : Fin 7) : P.vertex s≠label t := by
    refine Fin.addCases (m:=4) (n:=3) ?_ ?_ t
    · intro r;simp only [label,Fin.append_left];exact apart s r
    intro r
    simp only [label,Fin.append_right]
    exact (U r).val.property s
  let order : List (Fin 7) := [0,1,4,5,6,2,3]
  let e (r s : Fin 7) := G.Adj (label r) (label s)
  have walk : Chain 0 order e := by
    refine ⟨by decide,?_⟩
    intro t
    change Fin 6 at t
    fin_cases t
    · exact Q.step 0
    · exact ha.1
    · exact aw
    · exact bw.symm
    · exact hb.1.symm
    exact Q.step 2
  obtain ⟨T,vertices⟩ := carrier G label once 0 order e walk (fun _ _ h=>h) 6 rfl
  apply absent
  apply C16Splice.insert G P T _ i j (by omega) (by omega) (by omega)
  · rw [vertices];exact enter
  · rw [vertices];exact leave
  intro s t;rw [vertices];exact clear s _

#print axioms distinct
end Erdos556External.C14Separation
namespace Erdos556External.C14TwoCuts
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35LocalRoute Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C14RouteData C14DualData C14Separation C14DualKeep ShortExteriorSplice
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000
universe u

def Boundary {V : Type u} {p : Nat} {G : SimpleGraph V}
    {P : Path G.Adj (p+1)} (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (r s : Fin 4) (K B rest : Finset (Exterior P Q apart)) (dropped : Finset (Fin 4)) :=
  s∉dropped ∧ K.card+B.card≤2 ∧
    (∀ z,Zone Q apart r K B z → ∀ a : Fin 4,a∉dropped → ¬G.Adj z.val.val (Q.vertex a)) ∧
    (∀ z,Zone Q apart r K B z → z∉rest) ∧
    (∀ z,Zone Q apart r K B z → ∀ w : Exterior P Q apart,w∉rest → w∉B →
      G.Adj z.val.val w.val.val → Zone Q apart r K B w)

theorem exclude {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (floor : 10≤δ)
    (payment : 9≤links+surplus) (access : 7≤links)
    (lo : 8≤p) (hi : p≤11)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (absent : ¬ExtendsBy P (13-p)) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (shape : i.val+6=j.val ∨ (10≤p ∧ i.val+7=j.val))
    (wide : i.val+7=j.val → 8≤links)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex j))
    (m : Fin 7) (F : Fin 6→V) (data : Support P Q m F)
    (K A B rest : Finset (Exterior P Q apart)) (L R : Finset (Fin 4))
    (fresh : ∀ z : Exterior P Q apart,z∉K → ∀ x,active m x → F x≠z.val.val)
    (first : Boundary Q apart 1 2 K A rest L) (second : Boundary Q apart 2 1 K B rest R)
    (budget : p+L.card+R.card+A.card+B.card+rest.card+surplus+loss m≤
      13+(∑ a : Fin 4,contacts P (F (row m a)))) : False := by
  classical
  obtain ⟨U,W,paid,left,right⟩ := C14DualKeep.prepare G P Q standard lo hi i j shape enter leave m F data
  obtain ⟨s1,tiny1,clear1,off1,ext1⟩ := first
  obtain ⟨s2,tiny2,clear2,off2,ext2⟩ := second
  have gap : i.val+6=j.val ∨ i.val+7=j.val := by omega
  have middle := C14ThreeCenter.enough G P Q apart standard hi i j gap enter leave
  have cut1 := cut G P Q apart minimum floor connected 1 2 (middle 1 (.inl rfl)) L s1 K A rest tiny1 U
    (fun t member z h=>left t member _ z.val.property (fresh z h.2.1) h.1) clear1 off1 ext1
  have cut2 := cut G P Q apart minimum floor connected 2 1 (middle 2 (.inr rfl)) R s2 K B rest tiny2 W
    (fun t member z h=>right t member _ z.val.property (fresh z h.2.1) h.1) clear2 off2 ext2
  have disj := C14Separation.distinct G P Q apart hi absent detour i j gap enter leave K A B rest
  have separate : (touch Q apart 1 K A rest).card+(touch Q apart 2 K B rest).card≤rest.card := by
    rw [←Finset.card_union_of_disjoint disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  unfold bonus at paid
  split at paid
  · rename_i h
    have extra := wide (by omega)
    omega
  omega

#print axioms exclude
end Erdos556External.C14TwoCuts

/-! Christian Hissibini, private. Three-edge detours with shifted safe contacts. -/
namespace Erdos556External.C14Recruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 12000000
universe u

open C14TwoCuts C14DualKeep C14RouteData C14DualData C14Separation
macro "c14ThreeCutFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even20Q3NoFansCut6 name.getId))
macro "c14ThreeFanFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "c14Even22SplitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22ThreeDetourSplit10 name.getId))

private theorem chord_count {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 4) :
    fourSum (fun r=>contacts Q (Q.vertex r))=6+
      2*((if G.Adj (Q.vertex 0) (Q.vertex 2) then 1 else 0)+
        (if G.Adj (Q.vertex 0) (Q.vertex 3) then 1 else 0)+
        (if G.Adj (Q.vertex 1) (Q.vertex 3) then 1 else 0)) :=
  (c14Even22SplitFact% Erdos556External.Even22ThreeDetourSplit10.chord_count) G Q

private theorem detour {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (absent : ¬OutsideExtension P Q)
    (middle : List V) (lo : 3≤middle.length) (hi : middle.length≤4)
    (once : (Q.vertex 0::(middle++[Q.vertex 3])).Nodup)
    (step : Erdos556Splices.Chain G.Adj (Q.vertex 0::(middle++[Q.vertex 3])))
    (clear : ∀ j v,v∈Q.vertex 0::(middle++[Q.vertex 3]) → P.vertex j≠v) : False := by
  let route := Q.vertex 0::(middle++[Q.vertex 3])
  have len : route.length=3+(middle.length-2)+1 := by simp [route];omega
  let R := Erdos556.IndexedPaths.ofList route ⟨once,step⟩ len
  apply absent
  refine ⟨middle.length-2,by omega,by omega,R,rfl,?_,?_⟩
  · change route[3+(middle.length-2)]'(by rw [len];omega)=Q.vertex 3
    rw [show route[3+(middle.length-2)] = route[middle.length+1] by
      apply getElem_congr rfl
      omega]
    change (middle++[Q.vertex 3])[middle.length]=Q.vertex 3
    rw [List.getElem_append_right (by omega)]
    simp
  · intro i j
    exact clear i _ (List.getElem_mem _)

theorem split {V : Type u} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (access : 7≤links)
    (long : 8≤p) (degreeFloor : 10≤δ) (payment : 9≤links+surplus) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (3+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (noStandard : ¬Extends P) (noDetour : ¬OutsideExtension P Q)
    (absent : ¬ShortExteriorSplice.ExtendsBy P (13-p))
    (start finish : Fin (p+1)) (shape : start.val+6=finish.val ∨ (10≤p ∧ start.val+7=finish.val))
    (small : start.val+7=finish.val → 8≤links)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex finish)) :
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
    have index (i : Fin 4) : (A i).val=Q.vertex i :=
      congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    have diagonal := OddDiagonalGapBudget.total G P Q apart noStandard
    have enum : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    have pFormula : fourSum (fun r=>contacts P (A r).val)+(p+4)/5≤p+4 := by
      simp [enum] at diagonal
      unfold fourSum
      simp only [index]
      omega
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
      have normalized : 4*δ≤fourSum (fun r=>contacts P (A r).val)+
          fourSum (fun r=>contacts Q (A r).val)+
          (Fintype.card {z // row 0 z}+Fintype.card {z // row 1 z}+
            Fintype.card {z // row 2 z}+Fintype.card {z // row 3 z}) := by
        unfold fourSum at counted ⊢
        dsimp only at counted ⊢
        rw [exterior_rows G P Q apart A 0,exterior_rows G P Q apart A 1,
          exterior_rows G P Q apart A 2,exterior_rows G P Q apart A 3] at counted
        exact counted
      change Fintype.card V=p+5+Fintype.card Z at order
      let a := G.Adj (Q.vertex 0) (Q.vertex 2)
      let b := G.Adj (Q.vertex 0) (Q.vertex 3)
      let c := G.Adj (Q.vertex 1) (Q.vertex 3)
      have parity : fourSum (fun r=>contacts Q (Q.vertex r))=6+
          2*((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)) := chord_count G Q
      let S (r : Fin 4) := (Finset.univ : Finset Z).filter (row r)
      have hit {r : Fin 4} {z : Z} (mem : z∈S r) : row r z := (Finset.mem_filter.mp mem).2
      have nil (r s : Fin 4) (closed : ∀ z,¬(row r z ∧ row s z)) : (S r∩S s).card=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z mem
        obtain ⟨lr,ls⟩ := Finset.mem_inter.mp mem
        exact closed z ⟨hit lr,hit ls⟩
      have consec {r s : Fin 4} (step : r.val+1=s.val) (z : Z) : ¬(row r z ∧ row s z) :=
        consecutive_disjoint G P Q apart noDetour h room r s step z
      have dis02 (has : c) (z : Z) : ¬(row 0 z ∧ row 2 z) := fun ⟨first,last⟩=>noLift
        (OddWindowChord.extend_right symmetric T (i:=0) (j:=2) (by decide) (by decide)
          z.val z.property first last.symm has)
      have dis13 (has : a) (z : Z) : ¬(row 1 z ∧ row 3 z) := fun ⟨first,last⟩=>noLift
        (OddWindowChord.extend_left symmetric T (i:=1) (j:=3) (by decide) (by decide) (by decide)
          z.val z.property first last.symm has)
      have atMostOne (u v : Fin 4) (gap : u.val+1<v.val) : (S u∩S v).card≤1 := by
        by_contra! larger
        let U := {z : Z // z∈S u∩S v}
        have eq : Fintype.card U=(S u∩S v).card := Fintype.card_of_subtype _ (fun _=>Iff.rfl)
        obtain ⟨select⟩ : Nonempty (Fin 2 ↪ U) :=
          Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin,eq] using
            (show 2≤(S u∩S v).card by omega))
        exact absence ⟨⟨u,v,gap,fun i=>(select i).val,fun _ _ eq=>select.injective (Subtype.ext eq),
          fun i=>hit (Finset.mem_inter.mp (select i).property).1,
          fun i=>hit (Finset.mem_inter.mp (select i).property).2⟩⟩
      have c01 := nil 0 1 (consec (by decide))
      have c12 := nil 1 2 (consec (by decide))
      have c23 := nil 2 3 (consec (by decide))
      have c03 := atMostOne 0 3 (by decide)
      have c02 := atMostOne 0 2 (by decide)
      have c13 := atMostOne 1 3 (by decide)
      have c02zero (has : c) : (S 0∩S 2).card=0 := nil 0 2 (dis02 has)
      have c13zero (has : a) : (S 1∩S 3).card=0 := nil 1 3 (dis13 has)
      let U := (((S 0∪S 1)∪S 2)∪S 3)
      let rest := (Finset.univ : Finset Z) \ U
      have restSize : U.card+rest.card=Fintype.card Z := by
        dsimp only [rest]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
        have limit := Finset.card_le_univ U
        omega
      have ledger := (c14ThreeFanFact% Erdos556External.TwoPathExtension.four_sets_bound) (S 0) (S 1) (S 2) (S 3)
      change (S 0).card+(S 1).card+(S 2).card+(S 3).card≤
        U.card+(S 0∩S 1).card+(S 0∩S 2).card+(S 0∩S 3).card+
          (S 1∩S 2).card+(S 1∩S 3).card+(S 2∩S 3).card at ledger
      have countAt (r : Fin 4) : Fintype.card {z // row r z}=(S r).card :=
        (c14ThreeFanFact% Erdos556External.TwoPathExtension.filter_card) _
      rw [countAt 0,countAt 1,countAt 2,countAt 3] at normalized
      have normalizedQ : 4*δ≤fourSum (fun r=>contacts P (A r).val)+
          fourSum (fun r=>contacts Q (Q.vertex r))+
          ((S 0).card+(S 1).card+(S 2).card+(S 3).card) := by
        simpa only [index] using normalized
      have physical (r : Fin 4) (z : Z) : row r z ↔ G.Adj (Q.vertex r) z.val.val := by
        change G.Adj (A r).val z.val.val ↔ _
        rw [index]
      have covered (z : Z) (outsideRest : z∉rest) : ∃ r,G.Adj (Q.vertex r) z.val.val := by
        have mem : z∈U := by
          by_contra no
          exact outsideRest (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩)
        simp only [U,Finset.mem_union] at mem
        rcases mem with ((mem|mem)|mem)|mem
        · exact ⟨0,(physical _ _).1 (hit mem)⟩
        · exact ⟨1,(physical _ _).1 (hit mem)⟩
        · exact ⟨2,(physical _ _).1 (hit mem)⟩
        exact ⟨3,(physical _ _).1 (hit mem)⟩
      have inS (r : Fin 4) (z : Z) (e : G.Adj (Q.vertex r) z.val.val) : z∈S r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(physical _ _).2 e⟩
      have noIn {r s : Fin 4} (empty : (S r∩S s).card=0) (z : Z)
          (u : G.Adj (Q.vertex r) z.val.val) (v : G.Adj (Q.vertex s) z.val.val) : False :=
        Finset.notMem_empty z ((Finset.card_eq_zero.mp empty) ▸ Finset.mem_inter.mpr ⟨inS r z u,inS s z v⟩)
      have witness {r s : Fin 4} (pos : 0 < (S r∩S s).card) :
          ∃ z : Z,G.Adj (Q.vertex r) z.val.val ∧ G.Adj (Q.vertex s) z.val.val := by
        obtain ⟨z,mem⟩ := Finset.card_pos.mp pos
        obtain ⟨hr,hs⟩ := Finset.mem_inter.mp mem
        exact ⟨z,(physical _ _).1 (hit hr),(physical _ _).1 (hit hs)⟩
      have blockedConsecutive (r s : Fin 4) (step : r.val+1=s.val) (z : Z)
          (first : G.Adj (Q.vertex r) z.val.val) (last : G.Adj (Q.vertex s) z.val.val) : False :=
        consec (r:=r) (s:=s) step z ⟨(physical _ _).2 first,(physical _ _).2 last⟩
      have noBothWings (h02 : 0 < (S 0∩S 2).card) (h13 : 0 < (S 1∩S 3).card) : False := by
        obtain ⟨x,x0,x2⟩ := witness h02
        obtain ⟨y,y1,y3⟩ := witness h13
        have different : x.val.val≠y.val.val :=
          fun same=>blockedConsecutive 0 1 (by decide) y
            (show G.Adj (Q.vertex 0) y.val.val from same ▸ x0) y1
        have distinctQ (i j : Fin 4) (ne : i≠j) : Q.vertex i≠Q.vertex j :=
          fun equal=>ne (Q.injective equal)
        have distinctZ (i : Fin 4) (z : Z) : Q.vertex i≠z.val.val :=
          fun equal=>z.property i (Subtype.ext equal)
        apply detour G P Q noDetour [x.val.val,Q.vertex 2,Q.vertex 1,y.val.val] (by simp) (by simp)
        · simp [List.nodup_cons,different,distinctZ,Ne.symm (distinctZ 2 x),Ne.symm (distinctZ 1 x),
            Ne.symm (distinctZ 3 x),Ne.symm (distinctZ 3 y),
            distinctQ 0 2 (by decide),distinctQ 0 1 (by decide),distinctQ 0 3 (by decide),
            distinctQ 2 1 (by decide),distinctQ 2 3 (by decide),distinctQ 1 3 (by decide)]
        · exact .cons x0 (.cons x2.symm (.cons (Q.step 1).symm
            (.cons y1 (.cons y3.symm (.single _)))))
        intro i v mem
        simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with e|e|e|e|e|e <;> subst v
        · exact apart i 0
        · exact x.val.property i
        · exact apart i 2
        · exact apart i 1
        · exact y.val.property i
        exact apart i 3

      have single : (S 0∩S 2).card+(S 1∩S 3).card≤1 := by
        by_cases x : 0<(S 0∩S 2).card
        · by_cases y : 0<(S 1∩S 3).card
          · exact (noBothWings x y).elim
          omega
        omega
      let B₁ := S 1 ∩ S 3
      let B₂ := S 0 ∩ S 2
      have cross (r t : Fin 4) (ctr : r=1 ∨ r=2) (ne : r≠t)
          (x y : Z) (adj : G.Adj x.val.val y.val.val) (first : G.Adj (Q.vertex r) x.val.val)
          (last : G.Adj (Q.vertex t) y.val.val) : False :=
        noDetour ((c14ThreeCutFact% Erdos556External.Even20Q3NoFansCut6.cross)
          G P Q apart r t ctr ne x y adj first last)
      have base (r : Fin 4) (ctr : r=1 ∨ r=2) (B : Finset Z) (x : Z)
          (inside : Zone Q apart r ∅ B x) (y : Z) (fresh : y∉rest) (clear : y∉B)
          (adj : G.Adj x.val.val y.val.val) : Zone Q apart r ∅ B y := by
        obtain ⟨s,edge⟩ := covered y fresh
        by_cases eq : r=s
        · subst s
          exact ⟨edge,Finset.notMem_empty _,clear⟩
        exact (cross r s ctr eq x y adj inside.1 edge).elim
      have quiet (r : Fin 4) (B : Finset Z) (x : Z) (inside : Zone Q apart r ∅ B x) : x∉rest := by
        intro member
        apply (Finset.mem_sdiff.mp member).2
        have z := inS r x inside.1
        simp only [U,Finset.mem_union]
        fin_cases r
        · exact .inl (.inl (.inl z))
        · exact .inl (.inl (.inr z))
        · exact .inl (.inr z)
        exact .inr z
      have first : Boundary Q apart 1 2 ∅ B₁ rest {1} := by
        refine ⟨by decide,by simp only [B₁,Finset.card_empty];omega,?_,quiet _ _,base _ (.inl rfl) _⟩
        intro x inside t distinct hit
        fin_cases t
        · exact blockedConsecutive 0 1 (by decide) x hit.symm inside.1
        · exact distinct (Finset.mem_singleton_self _)
        · exact blockedConsecutive 1 2 (by decide) x inside.1 hit.symm
        exact inside.2.2 (Finset.mem_inter.mpr ⟨inS _ _ inside.1,inS _ _ hit.symm⟩)
      have last : Boundary Q apart 2 1 ∅ B₂ rest {2} := by
        refine ⟨by decide,by simp only [B₂,Finset.card_empty];omega,?_,quiet _ _,base _ (.inr rfl) _⟩
        intro x inside t distinct hit
        fin_cases t
        · exact inside.2.2 (Finset.mem_inter.mpr ⟨inS _ _ hit.symm,inS _ _ inside.1⟩)
        · exact blockedConsecutive 1 2 (by decide) x hit.symm inside.1
        · exact distinct (Finset.mem_singleton_self _)
        exact blockedConsecutive 2 3 (by decide) x inside.1 hit.symm
      let F (r : Fin 6) := Q.vertex ⟨r.val%4,by omega⟩
      have fresh (z : Z) (_ : z∉(∅ : Finset Z)) (x : Fin 6) : F x≠z.val.val :=
        fun eq=>z.property _ (Subtype.ext eq)
      have e01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
      have e12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
      have e23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
      have finishCase (m : Fin 7) (plain : m.val<4)
          (ok : ∀ x y,C14RouteData.adj m x y → G.Adj (F x) (F y))
          (fits : fourSum (fun r=>contacts Q (Q.vertex r))+2*((S 0∩S 2).card+(S 1∩S 3).card)+loss m≤15) : False := by
        have support : Support P Q m F := by
          refine ⟨ok,fun i x _=>apart i _,?_,rfl,rfl,rfl,rfl⟩
          intro x y hx hy eq
          have value : x.val%4=y.val%4 := congrArg Fin.val (Q.injective eq)
          unfold active at hx hy
          exact Fin.ext (by omega)
        apply C14TwoCuts.exclude G minimum degreeFloor payment access long roof connected P Q apart
          noStandard absent noDetour start finish shape small enter leave m F support ∅ B₁ B₂ rest {1} {2}
          (fun z h x _=>fresh z h x) first last
        have point (r : Fin 4) : F (C14RouteData.row m r)=(A r).val := by
          rw [index,C14RouteData.row,ite_eq_left plain]
          exact congrArg Q.vertex (Fin.ext (Nat.mod_eq_of_lt r.isLt))
        have sumP : (∑ r : Fin 4,contacts P (F (C14RouteData.row m r)))=
            fourSum (fun r=>contacts P (A r).val) := by
          simp [enum,point,fourSum,Nat.add_assoc]
        rw [sumP,Finset.card_singleton,Finset.card_singleton]
        dsimp only [B₁,B₂]
        omega
      by_cases eb : b
      · apply finishCase 2 (by decide)
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> (first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact eb | exact eb.symm | (exfalso;revert hxy;decide +kernel))
        rw [show loss 2=3 by decide +kernel]
        by_cases aa : a
        · have aa0 := c13zero aa
          by_cases cc : c
          · have cc0 := c02zero cc
            rw [ite_eq_left aa,ite_eq_left eb,ite_eq_left cc] at parity
            omega
          rw [ite_eq_left aa,ite_eq_left eb,ite_eq_right cc] at parity
          omega
        split_ifs at parity <;> omega
      by_cases ea : a
      · apply finishCase 1 (by decide)
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> (first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact ea | exact ea.symm | (exfalso;revert hxy;decide +kernel))
        rw [show loss 1=4 by decide +kernel]
        have aa0 := c13zero ea
        by_cases cc : c
        · have cc0 := c02zero cc
          rw [ite_eq_left ea,ite_eq_right eb,ite_eq_left cc] at parity
          omega
        rw [ite_eq_left ea,ite_eq_right eb,ite_eq_right cc] at parity
        omega
      by_cases ec : c
      · apply finishCase 3 (by decide)
        · intro x y hxy
          fin_cases x <;> fin_cases y <;> (first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | exact ec | exact ec.symm | (exfalso;revert hxy;decide +kernel))
        rw [show loss 3=4 by decide +kernel]
        rw [ite_eq_right ea,ite_eq_right eb,ite_eq_left ec] at parity
        omega
      apply finishCase 0 (by decide)
      · intro x y hxy
        fin_cases x <;> fin_cases y <;> (first | exact e01 | exact e01.symm | exact e12 | exact e12.symm | exact e23 | exact e23.symm | (exfalso;revert hxy;decide +kernel))
      rw [show loss 0=6 by decide +kernel]
      rw [ite_eq_right ea,ite_eq_right eb,ite_eq_right ec] at parity
      omega
    obtain ⟨good⟩ := double
    have pos (i : Fin 4) : (A i).val=Q.vertex i := congrArg Q.vertex (Fin.ext (Nat.zero_add _))
    exact ⟨⟨good.first,good.last,good.gap,good.vertices,good.distinct,
      fun j=>by simpa only [row,pos] using good.starts j,
      fun j=>by simpa only [row,pos] using good.ends j⟩⟩

#print axioms split
end Erdos556External.C14Recruit
