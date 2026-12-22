module
public meta import Lean.PrivateName
import all Odd34FanPhysical
import all C32DetachedRowCharge
import all Odd33TaggedAccounting
import all Odd35LocalRoute
import all CroppedUnorderedGapBudget
import all Erdos556External.Even47DetourIncidence
import all C22FourSparseData
import all C36ThreeFanData
import all Odd35StockSets
import all Odd31ThreeDetour10
namespace Erdos556External.C16Sprig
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
    (xy : G.Adj x y) (xz : G.Adj x z) (zy : G.Adj z y)
    (a b : Fin (p+1)) (left : G.Adj (P.vertex a) x) (right : G.Adj y (P.vertex b))
    (lo : a.val+2≤b.val) (hi : b.val≤a.val+3) : False := by
  let T : Path G.Adj 3 :=
    ⟨(fun s=>if s=0 then x else if s=1 then z else y),by intro s t eq;fin_cases s <;> fin_cases t <;>
      first | rfl | exact (G.ne_of_adj xy eq).elim | exact (G.ne_of_adj xy.symm eq).elim |
        exact (G.ne_of_adj xz eq).elim | exact (G.ne_of_adj xz.symm eq).elim |
        exact (G.ne_of_adj zy eq).elim | exact (G.ne_of_adj zy.symm eq).elim,
     by intro k;fin_cases k;exact xz;exact zy⟩
  have clean (s : Fin (p+1)) (r : Fin 3) : P.vertex s≠T.vertex r := by
    fin_cases r
    · exact clear s
    · exact off s
    exact away s
  exact standard (bridge_detour P (r:=2) T clean a b (by omega) (by omega) (by omega) left right)

def Shared {V : Type u} {p : Nat} {G : SimpleGraph V} (P : Path G.Adj (p+1)) (x y : V) :=
   ∃ z : V,(∀ i,P.vertex i≠z) ∧ G.Adj x z ∧ G.Adj z y

theorem bounded {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (standard : ¬Extends P) (roof : p≤13)
    (x a b : V) (clear : ∀ s,P.vertex s≠x) (offA : ∀ s,P.vertex s≠a) (offB : ∀ s,P.vertex s≠b)
    (i j : Fin (p+1)) (sep : i.val+7=j.val ∨ i.val+8=j.val)
    (left : G.Adj (P.vertex i) a) (right : G.Adj b (P.vertex j))
    (hit : (G.Adj x a ∧ G.Adj x b) ∨ (G.Adj x a ∧ Shared P x a) ∨
      (G.Adj x b ∧ Shared P x b)) : contacts P x≤6 := by
  classical
  let C := {u : Fin (p+1) // G.Adj x (P.vertex u)}
  have skip : ∃ t : Fin 7,∀ c : C,c.val.val/2≠t.val := by
    have before (e : G.Adj x a) (nonzero : i.val≠0) : ∃ t : Fin 7,∀ c : C,c.val.val/2≠t.val := by
      by_cases parity : i.val%2=0
      · refine ⟨⟨(i.val-2)/2,by omega⟩,?_⟩
        intro c h
        change c.val.val/2=(i.val-2)/2 at h
        exact near P standard x a clear offA e c.val i c.property.symm left.symm (by omega) (by omega)
      refine ⟨⟨(i.val+1)/2,by omega⟩,?_⟩
      intro c h
      change c.val.val/2=(i.val+1)/2 at h
      exact near P standard a x offA clear e.symm i c.val left c.property (by omega) (by omega)
    have after (e : G.Adj x b) (ne : j.val≠13) : ∃ t : Fin 7,∀ c : C,c.val.val/2≠t.val := by
      by_cases parity : j.val%2=0
      · refine ⟨⟨(j.val-2)/2,by omega⟩,?_⟩
        intro c h
        change c.val.val/2=(j.val-2)/2 at h
        exact near P standard x b clear offB e c.val j c.property.symm right (by omega) (by omega)
      refine ⟨⟨(j.val+1)/2,by omega⟩,?_⟩
      intro c h
      change c.val.val/2=(j.val+1)/2 at h
      exact near P standard b x offB clear e.symm j c.val right.symm c.property (by omega) (by omega)
    rcases hit with ⟨e,f⟩|⟨e,z,away,xz,za⟩|⟨f,z,away,xz,zb⟩
    · by_cases h : i.val=0
      · exact after f (by omega)
      exact before e h
    · by_cases h : i.val=0
      · refine ⟨1,?_⟩
        intro c H
        change c.val.val/2=1 at H
        exact tri P standard a x z offA clear away e.symm za.symm xz.symm i c.val left c.property (by omega) (by omega)
      exact before e h
    by_cases h : j.val=13
    · refine ⟨5,?_⟩
      intro c H
      change c.val.val/2=5 at H
      exact tri P standard x b z clear offB away f xz zb c.val j c.property.symm right (by omega) (by omega)
    exact after f h
  obtain ⟨t,miss⟩ := skip
  let encode (a : C) : Fin 7 := ⟨a.val.val/2,by have := a.val.isLt;omega⟩
  have noStep (a b : C) (next : a.val.val+1=b.val.val) : False := by
    let T : Path G.Adj 1 := ⟨fun _=>x,fun _ _ _=>Subsingleton.elim _ _,fun k=>Fin.elim0 k⟩
    exact standard (bridge_detour P (r:=0) T (fun s _=>clear s) a.val b.val
      (by omega) (by omega) (by omega) a.property.symm b.property)
  have unique : Function.Injective encode := by
    intro a b eq
    have same : a.val.val/2=b.val.val/2 := congrArg Fin.val eq
    have one : a.val.val+1≠b.val.val := noStep a b
    have two : b.val.val+1≠a.val.val := noStep b a
    exact Subtype.ext (Fin.ext (by omega))
  let B := (Finset.univ : Finset (Fin 7)).erase t
  let pack (a : C) : {y // y∈B} := ⟨encode a,Finset.mem_erase.mpr
    ⟨fun eq=>miss a (congrArg Fin.val eq),Finset.mem_univ _⟩⟩
  have count := Fintype.card_le_of_injective pack (fun _ _ eq=>unique (congrArg Subtype.val eq))
  rw [Fintype.card_coe,show B.card=6 by simp [B]] at count
  exact count
#print axioms bounded
end Erdos556External.C16Sprig


namespace Erdos556External.C16Detached
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem impossible {V : Type u} [Fintype V] {p q δ surplus t n : Nat} (G : SimpleGraph V)
    (minimum : ∀ x, δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (rows : Fin 5→Outside P)
    (tag : Fin t→Exterior P Q apart) (once : Function.Injective tag)
    (separate : ∀ i j : Fin 5,i≠j→∀ z : Exterior P Q apart,(∀ a,z≠tag a)→
      G.Adj (rows i).val z.val.val→G.Adj (rows j).val z.val.val→False)
    (T : Path G.Adj (n+1)) (disjoint : ∀ i j,P.vertex i≠T.vertex j)
    (placement : Fin 4→Fin (n+1)) (injective : Function.Injective placement)
    (onCarrier : ∀ i,T.vertex (placement i)=(rows (i.castAdd 1)).val)
    {weight : Nat}
    (onTags : (∑ i,contacts Q (rows i).val)+
      (∑ a : Fin t,Fintype.card {i : Fin 5 // G.Adj (rows i).val (tag a).val.val})≤weight)
    {cap : Nat} (sparse : contacts P (rows 4).val≤cap)
    (strict : n+1+cap+weight < δ+surplus+q+2+t+(p+n+1)/5) : False := by
  classical
  have onP := CroppedUnorderedGapBudget.selected_injective G P T disjoint standard placement injective
  simp only [onCarrier] at onP
  have totalContacts : (∑ i : Fin 5,contacts P (rows i).val)=
      (∑ i : Fin 4,contacts P (rows (i.castAdd 1)).val)+contacts P (rows 4).val := by
    have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
    have five : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide +kernel
    rw [four,five]
    rw [Finset.sum_insert (by decide : (0 : Fin 4)∉({1,2,3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4)∉({2,3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4)∉({3} : Finset (Fin 4))),Finset.sum_singleton]
    rw [Finset.sum_insert (by decide : (0 : Fin 5)∉({1,2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5)∉({2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5)∉({3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5)∉({4} : Finset (Fin 5))),Finset.sum_singleton]
    change contacts P (rows 0).val+(contacts P (rows 1).val+(contacts P (rows 2).val+
      (contacts P (rows 3).val+contacts P (rows 4).val)))=
      contacts P (rows 0).val+(contacts P (rows 1).val+(contacts P (rows 2).val+contacts P (rows 3).val))+
        contacts P (rows 4).val
    omega
  have detached := BicycleLengthBound.contacts_sparse G P standard (rows 4).val (rows 4).property
  have order := split_order G P Q apart
  have charged := Odd33TaggedAccounting.charge G minimum P Q apart rows tag once separate
  rw [totalContacts] at charged
  omega

#print axioms impossible
end Erdos556External.C16Detached


namespace Erdos556External.C16Q3FanAcquire
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem recruit {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 11≤δ) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) :
    ∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧
      (G.Adj (Q.vertex 0) z.val.val ∨ G.Adj (Q.vertex 3) z.val.val) := by
  classical
  by_contra! fails
  let Z := Exterior P Q apart
  let pick (i : Fin 2) : Fin 4 := if i=0 then 0 else 3
  have injective : Function.Injective pick := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [pick]
  let debt := if G.Adj (Q.vertex 0) (Q.vertex 3) then 5 else 4
  have each (i : Fin 2) : δ≤ contacts P (Q.vertex (pick i))+debt := by
    let x : Outside P := ⟨Q.vertex (pick i),fun j=>apart j (pick i)⟩
    let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
    have sub : N⊆({b,c}:Finset Z) := by
      intro z member
      have hit := (Finset.mem_filter.mp member).2
      by_cases hb : z=b
      · simp [hb]
      by_cases hc : z=c
      · simp [hc]
      have bad := fails z hb hc
      by_cases zero : i=0
      · exact False.elim (bad.1 (by simpa [x,pick,zero] using hit))
      exact False.elim (bad.2 (by simpa [x,pick,zero] using hit))
    have cardN : N.card≤2 := by
      have bound := Finset.card_insert_le b ({c}:Finset Z)
      rw [Finset.card_singleton] at bound
      exact (Finset.card_le_card sub).trans bound
    have qCap : contacts Q x.val≤3 :=
      contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q (pick i)
    have lower := minimum x.val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
      exterior_rows G P Q apart (fun _=>x) 0] at lower
    have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
    rw [outside] at lower
    change δ≤contacts P x.val+debt
    by_cases adj : G.Adj (Q.vertex 0) (Q.vertex 3)
    · rw [show debt=5 from ite_eq_left adj];omega
    rw [show debt=4 from ite_eq_right adj]
    have left (j : Fin 4) (hit : G.Adj x.val (Q.vertex j)) : j≠0 ∧ j≠3 := by
      by_cases zero : i=0
      · have x0 : x.val=Q.vertex 0 := by simp [x,pick,zero]
        rw [x0] at hit
        exact ⟨fun eq=>G.ne_of_adj hit (congrArg Q.vertex eq.symm),fun eq=>adj (eq ▸ hit)⟩
      have x3 : x.val=Q.vertex 3 := by simp [x,pick,zero]
      rw [x3] at hit
      exact ⟨fun eq=>adj (eq ▸ hit.symm),fun eq=>G.ne_of_adj hit (congrArg Q.vertex eq.symm)⟩
    have cap : contacts Q x.val≤2 := by
      let embed (t : {j : Fin 4 // G.Adj x.val (Q.vertex j)}) : {j : Fin 4 // j≠0 ∧ j≠3} :=
        ⟨t.val,left t.val t.property⟩
      have upper := Fintype.card_le_of_injective embed (fun _ _ eq=>Subtype.ext
        (congrArg (fun y : {j : Fin 4 // j≠0 ∧ j≠3}=>y.val) eq))
      rwa [show Fintype.card {j : Fin 4 // j≠0 ∧ j≠3}=2 by decide +kernel] at upper
    omega
  have a := each 0
  have d := each 1
  by_cases adj : G.Adj (Q.vertex 0) (Q.vertex 3)
  · obtain ⟨T,t0,t1⟩ := C16Sprig.pair _ _ adj
    have clean (k : Fin (p+1)) (r : Fin 2) : P.vertex k≠T.vertex r := by
      fin_cases r
      · change P.vertex k≠T.vertex 0;rw [t0];exact apart k 0
      change P.vertex k≠T.vertex 1;rw [t1];exact apart k 3
    have upper := CroppedUnorderedGapBudget.selected_injective G P (q:=1) T clean standard
      (fun x : Fin 2=>x) (fun _ _ eq=>eq)
    have two : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
    rw [two,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at upper
    simp only [t0,t1] at upper
    change δ≤contacts P (Q.vertex 0)+debt at a
    change δ≤contacts P (Q.vertex 3)+debt at d
    rw [show debt=5 from ite_eq_left adj] at a d
    omega
  have upper := CroppedUnorderedGapBudget.selected_injective G P Q apart standard pick injective
  rw [show debt=4 from ite_eq_right adj] at a d
  have two : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
  rw [two,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at upper
  omega

#print axioms recruit
end Erdos556External.C16Q3FanAcquire


namespace Erdos556External.C16Q3FanData
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData C36ThreeFanData
open C22FourSparseData (Rule)
open scoped BigOperators
set_option autoImplicit false

structure Model where
  edges : Edges
  neighbors : Finset (Fin 6)

def graph (M : Model) (i j : Fin 7) : Bool :=
  if hi : i.val < 6 then
    if hj : j.val < 6 then decide (link M.edges ⟨i.val,hi⟩ ⟨j.val,hj⟩)
    else decide ((⟨i.val,hi⟩ : Fin 6) ∈ M.neighbors)
  else if hj : j.val < 6 then decide ((⟨j.val,hj⟩ : Fin 6) ∈ M.neighbors)
  else false

def Verified (R : Rule) : Prop :=
  R.rows.length=5 ∧ R.rows.Nodup ∧
  (∀ i : Fin 4,(R.carrier.contains (R.atRow (i.castAdd 1)))=true) ∧
  Chain 0 R.carrier (fun i j=>R.allowed i j=true) ∧
  (∀ i j : Fin 5,i≠j → Detour (q:=3) (some (0:Fin 7)) (some 3)
    (R.route (R.atRow i) (R.atRow j)) (R.gain (R.atRow i) (R.atRow j)))

instance (R : Rule) : Decidable (Verified R) := by unfold Verified; infer_instance

def costQ (M : Model) (R : Rule) : Nat :=
  ∑ i : Fin 5,Fintype.card {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true}

def costTag (M : Model) (R : Rule) (j : Fin 3) : Nat :=
  Fintype.card {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 4 j)=true}

def shift (length : Nat) : Nat :=
  (([5, 6, 7, 7, 8, 9, 10, 11] : List Nat)[length % 8]?).getD 0

theorem shift_le (p length : Nat) (lo : 10≤p) (hi : p≤13) (small : length≤7) :
    length+(p+2)/2≤shift length+(p+length)/5 := by
  have audit : ∀ (p : Fin 14) (l : Fin 8), 10≤p.val →
      l.val+(p.val+2)/2≤shift l.val+(p.val+l.val)/5 := by decide +kernel
  exact audit ⟨p,by omega⟩ ⟨length,by omega⟩ lo

def Tight (M : Model) (R : Rule) : Prop :=
  let a := R.atRow 4
  (graph M a 0=true ∧ graph M a 3=true) ∨
  (graph M a 0=true ∧ ∃ y,graph M a y=true ∧ graph M y 0=true) ∨
  (graph M a 3=true ∧ ∃ y,graph M a y=true ∧ graph M y 3=true)
instance (M : Model) (R : Rule) : Decidable (Tight M R) := by unfold Tight; infer_instance

def Fits (M : Model) (R : Rule) : Prop :=
  (R.need.all fun e=>graph M e.1 e.2)=true ∧ R.carrier.length≤7 ∧
  (shift R.carrier.length+costQ M R+(∑ j : Fin 3,costTag M R j)<23 ∨
    (Tight M R ∧ R.carrier.length+6+costQ M R+(∑ j : Fin 3,costTag M R j)<23+(10+R.carrier.length)/5))

instance (M : Model) (R : Rule) : Decidable (Fits M R) := by unfold Fits; infer_instance

def Direct (M : Model) (order : List (Fin 7)) : Prop :=
  Detour (q:=3) 0 3 order (fun i j=>graph M i j=true)

instance (M : Model) (order : List (Fin 7)) : Decidable (Direct M order) := by
  unfold Direct
  infer_instance

def Choice (E : Edges) : Prop :=
  (∃ order,Detour (q:=3) 0 3 order (link E)) ∨
  ∀ F : Finset (Fin 6),0∈F ∨ 3∈F →
    (∃ order,Direct ⟨E,F⟩ order) ∨ (∃ R,Verified R ∧ Fits ⟨E,F⟩ R)

def mixedEdges (mirror wing rim joined : Bool) : Edges :=
  [(0,1),(1,2),(2,3),(0,5),(3,5)] ++
    (if mirror then [(1,4),(3,4)] else [(0,4),(2,4)]) ++
    (if wing then (if mirror then [(1,3)] else [(0,2)]) else []) ++
    (if rim then [(0,3)] else []) ++ (if joined then [(4,5)] else [])

#print axioms shift_le
end Erdos556External.C16Q3FanData


namespace Erdos556External.C16Q3FanChoices
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData C36ThreeFanData C16Q3FanData
open C22FourSparseData (Rule)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def directCatalog : List (List (Fin 7)) := [[0, 6, 1, 2, 3], [0, 1, 2, 6, 3], [0, 4, 6, 5, 3], [0, 6, 4, 1, 2, 3], [0, 2, 1, 6, 3], [0, 6, 4, 2, 3], [0, 6, 2, 1, 3], [0, 1, 4, 6, 3], [0, 6, 4, 5, 3], [0, 6, 5, 4, 3], [0, 1, 2, 4, 6, 3], [0, 1, 6, 5, 3], [0, 5, 6, 2, 3], [0, 5, 4, 6, 3], [0, 1, 2, 5, 6, 3], [0, 6, 5, 1, 2, 3], [0, 4, 5, 6, 3], [0, 4, 2, 1, 6, 3], [0, 4, 6, 2, 3], [0, 6, 5, 2, 3], [0, 1, 6, 4, 3], [0, 6, 2, 1, 4, 3], [0, 1, 5, 6, 3]]
private def paidCatalog : List Rule := [
  ⟨[(0,1), (0,4), (0,6), (1,2), (2,3), (3,4), (3,5)],[1, 2, 4, 6, 5],[1, 2, 3, 4, 0, 6],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (3,4), (3,5), (3,6)],[1, 2, 4, 6, 5],[2, 1, 0, 4, 3, 6],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩,
  ⟨[(0,1), (0,6), (1,2), (1,4), (2,3), (3,4), (3,5)],[1, 2, 4, 5, 6],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (0,6), (1,2), (2,3), (2,4), (3,5)],[1, 2, 4, 5, 6],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 2, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (2,4), (2,5)],[1, 2, 3, 4, 5],[1, 0, 4, 2, 3],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 4, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((3,4),[some 0, some 1, some 2, some 4, none, some 3]), ((3,5),[some 0, some 1, some 2, some 5, none, some 3]), ((4,5),[some 0, some 4, none, some 5, some 2, some 3])]⟩,
  ⟨[(0,1), (0,5), (1,2), (1,4), (2,3), (3,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[2, 1, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3]), ((4,6),[some 0, some 1, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩,
  ⟨[(0,1), (1,2), (1,4), (1,5), (2,3), (3,4), (3,5)],[0, 1, 2, 4, 5],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 4, some 3]), ((0,4),[some 0, none, some 4, some 1, some 2, some 3]), ((0,5),[some 0, none, some 5, some 1, some 2, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((4,5),[some 0, some 1, some 4, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (1,2), (2,3), (2,4), (3,5), (3,6)],[1, 2, 4, 5, 6],[1, 2, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 4, none, some 6, some 3]), ((5,6),[some 0, some 5, none, some 6, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,6), (1,2), (2,3), (3,4), (3,5), (4,5)],[1, 2, 4, 5, 6],[2, 1, 0, 4, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 6, none, some 1, some 2, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (1,2), (1,6), (2,3), (3,4), (3,5), (3,6)],[1, 2, 4, 6, 5],[2, 1, 6, 3, 4],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 1, some 6, none, some 4, some 3]), ((5,6),[some 0, some 1, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,6), (1,2), (2,3), (3,4), (3,5), (4,6)],[1, 2, 4, 6, 5],[2, 1, 0, 4, 6],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 4, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 4, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 6, none, some 4, some 3]), ((5,6),[some 0, some 4, some 6, none, some 5, some 3])]⟩,
  ⟨[(0,1), (0,4), (0,5), (0,6), (1,2), (2,3), (3,4), (3,5), (5,6)],[1, 2, 5, 6, 4],[2, 1, 0, 5, 6],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((1,6),[some 0, some 1, none, some 6, some 5, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3]), ((2,6),[some 0, some 5, some 6, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3]), ((4,6),[some 0, some 4, none, some 6, some 5, some 3]), ((5,6),[some 0, some 6, none, some 5, some 3])]⟩
]

private def found (M : Model) : Prop :=
  (∃ order∈directCatalog,Direct M order) ∨ (∃ R∈paidCatalog,Fits M R)

private instance (M : Model) : Decidable (found M) := by unfold found; infer_instance

private def checks (E : Edges) : Bool :=
  (List.finRange 7).all fun n=>
    (Odd35StockSets.enumerate n.val (List.finRange 6)).all fun row =>
      decide (0∈row.toFinset ∨ 3∈row.toFinset → found ⟨E,row.toFinset⟩)

private theorem verified : (paidCatalog.all fun R=>decide (Verified R))=true := by decide +kernel

private theorem ofChecked (E : Edges) (h : checks E=true) : Choice E := by
  right
  intro F hit
  have small := F.card_le_univ
  rw [Fintype.card_fin] at small
  obtain ⟨row,inEnum,eq⟩ := Odd35StockSets.covers F.card (List.finRange 6) F rfl
    (fun i _=>List.mem_finRange i)
  let n : Fin 7 := ⟨F.card,by omega⟩
  have valid := List.all_eq_true.mp h n (List.mem_finRange n)
  have matchRow := of_decide_eq_true (List.all_eq_true.mp valid row inEnum)
  rw [eq] at matchRow
  rcases matchRow hit with ⟨order,_,r⟩|⟨R,inCat,fit⟩
  · exact .inl ⟨order,r⟩
  exact .inr ⟨R,of_decide_eq_true (List.all_eq_true.mp verified R inCat),fit⟩

theorem choose (mode : Fin 3) (a b c d : Bool) : Choice (routeEdges mode a b c d) := by
  fin_cases mode <;> cases a <;> cases b <;> cases c <;> cases d
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

theorem mixed (mirror a b d : Bool) : Choice (mixedEdges mirror a b d) := by
  cases mirror <;> cases a <;> cases b <;> cases d
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 2, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact ofChecked _ (by decide +kernel)
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

#print axioms choose
#print axioms mixed
end Erdos556External.C16Q3FanChoices


namespace Erdos556External.C16Q3FanExecute
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute Odd31ThreeFanData Odd34FanData Odd34FanPhysical C36ThreeFanData
open C16Q3FanData
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

private def triple {α : Type u} (b c z : α) (i : Fin 3) : α :=
  if i=0 then b else if i=1 then c else z

private theorem triple_inj {α : Type u} (b c z : α) (bc : b≠c) (zb : z≠b) (zc : z≠c) :
    Function.Injective (triple b c z) := by
  intro i j same
  fin_cases i <;> fin_cases j <;> simp_all [triple]

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 11≤δ) (credit : 15≤δ+surplus) (long : 10≤p) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (start finish : Fin (p+1)) (gap : start.val+7=finish.val ∨ start.val+8=finish.val)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex finish))
    (b c : Exterior P Q apart) (different : b≠c)
    (E : Edges) (geometry : ∀ i j,link E i j ↔ G.Adj (labels b c i) (labels b c j))
    (catalog : Choice E) : False := by
  classical
  rcases catalog with ⟨L,route⟩|catalog
  · exact detour (Odd35LocalRoute.extend G P Q (labels b c) (labels_inj b c different)
      (away b c) 0 3 (label_first b c) (label_last b c) L (link E) route
        (fun i j=>(geometry i j).mp))
  obtain ⟨z,zb,zc,anchor⟩ := C16Q3FanAcquire.recruit G minimum stock roof P Q apart standard b c
  let F : Finset (Fin 6) := Finset.univ.filter (fun i=>G.Adj (labels b c i) z.val.val)
  have hits (i : Fin 6) : i∈F ↔ G.Adj (labels b c i) z.val.val := by simp [F]
  have hit : 0∈F ∨ 3∈F := by
    rw [hits,hits]
    exact anchor
  let M : Model := ⟨E,F⟩
  let tags := triple b c z
  have tagsInj := triple_inj b c z different zb zc
  let label : Fin 7→V := Fin.append Q.vertex (fun k : Fin 3=>(tags k).val.val)
  have first : label 0=Q.vertex 0 := rfl
  have last : label 3=Q.vertex 3 := rfl
  have extra : label 6=z.val.val := rfl
  have renamed (i : Fin 6) : label (Fin.castAdd 1 i)=labels b c i := by fin_cases i <;> rfl
  have fresh (i : Fin 6) : labels b c i≠z.val.val := by
    refine Fin.addCases (m:=4) (n:=2) ?_ ?_ i
    · intro j eq
      apply z.property j
      rw [labels,Fin.append_left] at eq
      exact Subtype.ext eq
    intro j eq
    rw [labels,Fin.append_right] at eq
    fin_cases j
    · exact zb (Subtype.ext (Subtype.ext eq.symm))
    exact zc (Subtype.ext (Subtype.ext eq.symm))
  have cases7 (i : Fin 7) : (∃ j : Fin 6,i=Fin.castAdd 1 j) ∨ i=6 := by
    by_cases h : i.val<6
    · exact .inl ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    exact .inr (Fin.ext (by have t := i.isLt;omega))
  have once : Function.Injective label := by
    intro i j eq
    rcases cases7 i with ⟨x,rfl⟩|rfl <;> rcases cases7 j with ⟨y,rfl⟩|rfl
    · rw [renamed,renamed] at eq
      exact congrArg (Fin.castAdd 1) (labels_inj b c different eq)
    · rw [renamed,extra] at eq
      exact (fresh x eq).elim
    · rw [extra,renamed] at eq
      exact (fresh y eq.symm).elim
    rfl
  have avoided (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠label j := by
    rcases cases7 j with ⟨x,rfl⟩|rfl
    · rw [renamed]
      exact away b c i x
    exact z.val.property i
  have physical (i j : Fin 7) : graph M i j=true ↔ G.Adj (label i) (label j) := by
    rcases cases7 i with ⟨x,rfl⟩|rfl <;> rcases cases7 j with ⟨y,rfl⟩|rfl
    · rw [renamed,renamed]
      simp only [graph,Fin.val_castAdd,x.isLt,y.isLt,dite_true,decide_eq_true_eq]
      exact geometry x y
    · rw [renamed,extra]
      simp [graph,M,x.isLt,hits]
    · rw [extra,renamed]
      rw [G.adj_comm]
      simp [graph,M,y.isLt,hits]
    rw [extra]
    simp [graph]
  have result := catalog F hit
  rcases result with ⟨route,certified⟩|⟨R,verified,fit⟩
  · exact detour (Odd35LocalRoute.extend G P Q label once avoided 0 3
      first last route (fun i j=>graph M i j=true) certified (fun i j=>(physical i j).mp))
  obtain ⟨rowLength,rowNodup,subset,walk,shares⟩ := verified
  obtain ⟨support,small,numerical⟩ : Fits M R := fit
  have knownEdges (i j : Fin 7) (hit : R.allowed i j=true) :
      G.Adj (label i) (label j) := by
    obtain ⟨edge,listed,same⟩ := List.any_eq_true.mp hit
    have existsEdge := (physical _ _).mp (List.all_eq_true.mp support edge listed)
    rcases (of_decide_eq_true same) with ⟨left,right⟩|⟨left,right⟩
    · rwa [left,right]
    rw [left,right]
    exact existsEdge.symm
  let row (i : Fin 5) : Outside P := ⟨label (R.atRow i),fun j=>avoided j _⟩
  have rowIdentity : Function.Injective R.atRow :=
    Odd35LocalRoute.injective 0 R.rows rowLength rowNodup
  have shared (i j : Fin 5) (differentRows : i≠j) (w : Exterior P Q apart) (awayTags : ∀ a,w≠tags a)
      (left : G.Adj (row i).val w.val.val) (right : G.Adj (row j).val w.val.val) : False := by
    let withZ (x : Option (Fin 7)) : V := x.elim w.val.val label
    have avoidsZ (x : Fin 7) : label x≠w.val.val := by
      refine Fin.addCases (m:=4) (n:=3) ?_ ?_ x
      · intro a
        simp only [label,Fin.append_left]
        intro eq
        exact w.property a (Subtype.ext eq)
      intro a
      simp only [label,Fin.append_right]
      exact fun eq=>awayTags a (Subtype.ext (Subtype.ext eq.symm))
    have named : Function.Injective withZ := by
      intro a d equal
      cases a with
      | none =>
        cases d with
        | none => rfl
        | some d => exact (avoidsZ d equal.symm).elim
      | some a =>
        cases d with
        | none => exact (avoidsZ a equal).elim
        | some d => exact congrArg some (once equal)
    have safe (a : Fin (p+1)) (x : Option (Fin 7)) : P.vertex a≠withZ x := by
      cases x with
      | none => exact w.val.property a
      | some x => exact avoided a x
    apply detour
    refine Odd35LocalRoute.extend G P Q withZ named safe (some 0) (some 3) first last
      (R.route (R.atRow i) (R.atRow j)) (R.gain (R.atRow i) (R.atRow j)) (shares i j differentRows) ?_
    intro x y edge
    cases x with
    | none =>
      cases y with
      | none => exact edge.elim
      | some y =>
        rcases edge with rfl|rfl
        · exact left.symm
        exact right.symm
    | some x =>
      cases y with
      | none =>
        rcases edge with rfl|rfl
        · exact left
        exact right
      | some y => exact knownEdges x y edge
  let n := R.carrier.length-1
  have inside (i : Fin 4) : R.atRow (i.castAdd 1)∈R.carrier :=
    List.contains_iff_mem.mp (subset i)
  have size : R.carrier.length=n+1 := by
    obtain ⟨i,_⟩ := List.mem_iff_get.mp (inside 0)
    have positive := Nat.zero_lt_of_lt i.isLt
    dsimp [n]
    omega
  obtain ⟨T,carrierTags⟩ := carrier G label once 0 R.carrier
    (fun i j=>R.allowed i j=true) walk knownEdges n size
  have atAny (i : Fin 5) (member : R.atRow i∈R.carrier) : ∃ j : Fin (n+1),T.vertex j=(row i).val := by
    obtain ⟨j,tag⟩ := List.mem_iff_get.mp member
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [carrierTags]
    change label (atIndex 0 R.carrier j.val)=label (R.atRow i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos R.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using tag
  have atCarrier (i : Fin 4) : ∃ j : Fin (n+1),T.vertex j=(row (i.castAdd 1)).val :=
    atAny _ (inside i)
  choose placement positions using atCarrier
  have injective : Function.Injective placement := by
    intro i j eq
    apply Fin.ext
    exact congrArg (fun x : Fin 5=>x.val) (rowIdentity (once
      ((positions i).symm.trans ((congrArg T.vertex eq).trans (positions j)))))
  have disjointT (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [carrierTags]
    exact avoided i _
  have countQ (i : Fin 5) : contacts Q (row i).val ≤
      Fintype.card {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true} := by
    let embed (j : {j : Fin 4 // G.Adj (row i).val (Q.vertex j)}) :
        {j : Fin 4 // graph M (R.atRow i) (Fin.castAdd 3 j)=true} :=
      ⟨j.val,(physical _ _).mpr (by simpa only [row,label,Fin.append_left] using j.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>countQ i)
  change _≤costQ M R at sumQ
  have countExt (j : Fin 3) :
      Fintype.card {i : Fin 5 // G.Adj (row i).val (tags j).val.val}≤costTag M R j := by
    let embed (i : {i : Fin 5 // G.Adj (row i).val (tags j).val.val}) :
        {i : Fin 5 // graph M (R.atRow i) (Fin.natAdd 4 j)=true} :=
      ⟨i.val,(physical _ _).mpr (by simpa only [row,tags,label,Fin.append_right] using i.property)⟩
    exact Fintype.card_le_of_injective embed (fun _ _ equal=>Subtype.ext (by have same := congrArg Subtype.val equal; exact same))
  have sumExt := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun j _=>countExt j)
  have loss (cap : Nat) (bound : contacts P (row 4).val≤cap)
      (paid : R.carrier.length+cap+costQ M R+(∑ j : Fin 3,costTag M R j)<23+(p+R.carrier.length)/5) : False := by
    rw [size] at paid
    exact C16Detached.impossible G minimum margin P Q apart standard row tags tagsInj shared
      T disjointT placement injective positions (Nat.add_le_add sumQ sumExt) bound (by omega)
  rcases numerical with basic|⟨tight,improved⟩
  · have saving := shift_le p R.carrier.length long roof small
    exact loss ((p+2)/2) (by
      have sparse := BicycleLengthBound.contacts_sparse G P standard (row 4).val (row 4).property
      omega) (by omega)
  apply loss 6 _ (by omega)
  apply C16Sprig.bounded G P standard roof (row 4).val (label 0) (label 3) (row 4).property
    (fun t=>avoided t 0) (fun t=>avoided t 3) start finish gap enter leave
  rcases tight with ⟨e,f⟩|⟨e,y,f,h⟩|⟨e,y,f,h⟩
  · exact .inl ⟨(physical _ _).mp e,(physical _ _).mp f⟩
  · exact .inr (.inl ⟨(physical _ _).mp e,label y,fun t=>avoided t y,(physical _ _).mp f,(physical _ _).mp h⟩)
  exact .inr (.inr ⟨(physical _ _).mp e,label y,fun t=>avoided t y,(physical _ _).mp f,(physical _ _).mp h⟩)

#print axioms exclude
end Erdos556External.C16Q3FanExecute


namespace Erdos556External.C16ThreeMixed
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical Odd35LocalRoute Odd31ThreeFanData C36ThreeFanData
open scoped Classical
set_option autoImplicit false
universe u

macro "c16ThreeMixedAnyFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd31ThreeDetour10 name.getId))

set_option maxHeartbeats 1800000 in
private theorem actual {V : Type u} (G : SimpleGraph V) {p : Nat}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (b c : Exterior P Q apart) (mirror wing rim joined : Bool)
    (aLink : (mirror=false ∧ wing=true) ↔ G.Adj (Q.vertex 0) (Q.vertex 2))
    (dLink : (mirror=true ∧ wing=true) ↔ G.Adj (Q.vertex 1) (Q.vertex 3))
    (eLink : rim=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3))
    (bLinks : ∀ r : Fin 4,
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) ↔ G.Adj (Q.vertex r) b.val.val)
    (cLinks : ∀ r : Fin 4,(r=0 ∨ r=3) ↔ G.Adj (Q.vertex r) c.val.val)
    (fLink : joined=true ↔ G.Adj b.val.val c.val.val) :
    ∀ i j,link (C16Q3FanData.mixedEdges mirror wing rim joined) i j ↔ G.Adj (labels b c i) (labels b c j) := by
  classical
  have s01 : G.Adj (Q.vertex 0) (Q.vertex 1) := Q.step 0
  have s12 : G.Adj (Q.vertex 1) (Q.vertex 2) := Q.step 1
  have s23 : G.Adj (Q.vertex 2) (Q.vertex 3) := Q.step 2
  have l0 : labels b c 0=Q.vertex 0 := rfl
  have l1 : labels b c 1=Q.vertex 1 := rfl
  have l2 : labels b c 2=Q.vertex 2 := rfl
  have l3 : labels b c 3=Q.vertex 3 := rfl
  have l4 : labels b c 4=b.val.val := rfl
  have l5 : labels b c 5=c.val.val := rfl
  have bReverse (r : Fin 4) : G.Adj b.val.val (Q.vertex r) ↔
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) :=
    (G.adj_comm _ _).trans (bLinks r).symm
  have cReverse (r : Fin 4) : G.Adj c.val.val (Q.vertex r) ↔ (r=0 ∨ r=3) :=
    (G.adj_comm _ _).trans (cLinks r).symm
  have aRev : G.Adj (Q.vertex 2) (Q.vertex 0) ↔ (mirror=false ∧ wing=true) := (G.adj_comm _ _).trans aLink.symm
  have dRev : G.Adj (Q.vertex 3) (Q.vertex 1) ↔ (mirror=true ∧ wing=true) := (G.adj_comm _ _).trans dLink.symm
  have eRev : G.Adj (Q.vertex 3) (Q.vertex 0) ↔ rim=true := (G.adj_comm _ _).trans eLink.symm
  have fRev : G.Adj c.val.val b.val.val ↔ joined=true := (G.adj_comm _ _).trans fLink.symm
  have tags (k : Tag) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by fin_cases k <;> decide
  intro i j
  cases mirror <;> cases wing <;> cases rim <;> cases joined <;>
    rcases tags i with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases tags j with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [link,C16Q3FanData.mixedEdges,l0,l1,l2,l3,l4,l5,G.irrefl,
      s01,s01.symm,s12,s12.symm,s23,s23.symm,←eLink,eRev,←aLink,←dLink,←fLink,
      ←bLinks,←cLinks,bReverse,cReverse,aRev,dRev,fRev]

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (degreeFloor : 11≤δ)
    (stock : 15≤δ+surplus) (long : 10≤p) (roof : p≤13)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 4) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (start finish : Fin (p+1)) (gap : start.val+7=finish.val ∨ start.val+8=finish.val)
    (enter : G.Adj (P.vertex start) (Q.vertex 0)) (leave : G.Adj (Q.vertex 3) (P.vertex finish))
    (catalogue : ∀ mirror wing rim joined,C16Q3FanData.Choice (C16Q3FanData.mixedEdges mirror wing rim joined))
    (b c : Exterior P Q apart) (different : b≠c)
    (mirror wing rim : Bool) (aLink : (mirror=false ∧ wing=true) ↔ G.Adj (Q.vertex 0) (Q.vertex 2))
    (dLink : (mirror=true ∧ wing=true) ↔ G.Adj (Q.vertex 1) (Q.vertex 3))
    (eLink : rim=true ↔ G.Adj (Q.vertex 0) (Q.vertex 3))
    (fromB : G.Adj (Q.vertex (if mirror then 1 else 0)) b.val.val)
    (toB : G.Adj (Q.vertex (if mirror then 3 else 2)) b.val.val)
    (fromC : G.Adj (Q.vertex 0) c.val.val) (toC : G.Adj (Q.vertex 3) c.val.val) : False := by
  classical
  let T := liftOutside P Q apart
  have noLift := ShortWindowDetours.no_lifted_extension P Q apart detour
  have sparse (z : Exterior P Q apart) : contacts Q z.val.val≤2 := by
    have degree := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift z.val z.property
    change 2*contacts Q z.val.val≤5 at degree
    omega
  have bLinks (r : Fin 4) :
      (if mirror then r=1 ∨ r=3 else r=0 ∨ r=2) ↔ G.Adj (Q.vertex r) b.val.val := by
    cases mirror
    · exact (c16ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        (by decide : (0 : Fin 4)≠2) fromB toB (sparse b) r
    · exact (c16ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
        (by decide : (1 : Fin 4)≠3) fromB toB (sparse b) r
  have cLinks (r : Fin 4) : (r=0 ∨ r=3) ↔ G.Adj (Q.vertex r) c.val.val :=
    (c16ThreeMixedAnyFact% Erdos556External.Odd31ThreeDetour10.fan_links) G Q _ _ _
      (by decide : (0 : Fin 4)≠3) fromC toC (sparse c) r
  let joined := decide (G.Adj b.val.val c.val.val)
  have fLink : joined=true ↔ G.Adj b.val.val c.val.val := Iff.of_eq decide_eq_true_eq
  exact C16Q3FanExecute.exclude G minimum margin degreeFloor stock long roof P Q apart standard detour start finish gap enter leave b c different
    (C16Q3FanData.mixedEdges mirror wing rim joined) (actual G P Q apart b c mirror wing rim joined aLink dLink eLink bLinks cLinks fLink)
    (catalogue mirror wing rim joined)

#print axioms exclude
end Erdos556External.C16ThreeMixed
