module
import all C14FourCount
import all C14FourPair03
import all C14FourPair04
import all C14FourPair13
import all C14FourPair14
import all C14FourAnchor1
import all C14FourAnchor5
import all Odd35LowWitness
namespace Erdos556External.C14FourRepeat
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute Odd29ContactRoutes
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
universe u
theorem at_core {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 10≤δ) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (b c : Exterior P Q apart) (i : Fin 5)
    (low : contacts P (Q.vertex i)+contacts Q (Q.vertex i)<δ)
    (offB : ¬G.Adj (Q.vertex i) b.val.val) (offC : ¬G.Adj (Q.vertex i) c.val.val) :
    ∃ z : Exterior P Q apart,z≠b ∧ z≠c ∧ G.Adj (Q.vertex i) z.val.val := by
  classical
  let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  change contacts P x.val+contacts Q x.val<δ at low
  have qCap : contacts Q x.val≤4 :=
    contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_contra! missing
  have noN : N=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    by_cases bEq : z=b
    · exact offB (bEq ▸ hit)
    by_cases cEq : z=c
    · exact offC (cEq ▸ hit)
    exact missing z bEq cEq hit
  rw [noN,Finset.card_empty] at lower
  omega

#print axioms at_core
theorem at_witness {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 10≤δ) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P)
    (outsideQ : Exterior P Q apart) (qCap : contacts Q outsideQ.val.val≤5)
    (low : contacts P outsideQ.val.val≤2)
    (excluded : Finset (Exterior P Q apart)) (small : excluded.card≤2) :
    ∃ z : Exterior P Q apart,z∉excluded ∧ G.Adj outsideQ.val.val z.val.val := by
  classical
  let x := outsideQ.val
  let Z := Exterior P Q apart
  let N := (Finset.univ : Finset Z).filter (fun z=>G.Adj x.val z.val.val)
  change contacts P x.val≤2 at low
  change contacts Q x.val≤5 at qCap
  have lower := minimum x.val
  rw [ShortWindowDetours.two_path_degree_split G P Q apart x,
    exterior_rows G P Q apart (fun _=>x) 0] at lower
  have outside : Fintype.card {z : Z // G.Adj x.val z.val.val}=N.card := Fintype.card_subtype _
  rw [outside] at lower
  by_contra! missing
  have sub : N⊆excluded := by
    intro z member
    have hit := (Finset.mem_filter.mp member).2
    exact Classical.byContradiction fun different=>missing z different hit
  have nCap := (Finset.card_le_card sub).trans small
  omega

#print axioms at_witness
private def extras {Z : Type u} (b c z u : Z) (i : Fin 4) : Z :=
  if i=0 then b else if i=1 then c else if i=2 then z else u

private theorem extras_inj {Z : Type u} (b c z u : Z) (bc : b≠c) (zb : z≠b) (zc : z≠c)
    (ub : u≠b) (uc : u≠c) (uz : u≠z) : Function.Injective (extras b c z u) := by
  intro i j equal
  fin_cases i <;> fin_cases j <;> simp_all [extras]
 

private def pair {Z : Type u} (b c : Z) (i : Fin 2) : Z := if i=0 then b else c
private theorem inj {Z : Type u} (b c : Z) (bc : b≠c) : Function.Injective (pair b c) := by
  intro i j equal
  fin_cases i <;> fin_cases j <;> simp_all [pair]

private def rule03 : C14FourCount2.Rule :=
  ⟨C14FourPair03.edges,C14FourPair03.pick,[((1,2),[some 0, some 1, none, some 2, some 3, some 4]), ((1,4),[some 0, some 5, some 3, some 2, some 1, none, some 4]), ((1,5),[some 0, some 1, none, some 5, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 3, some 4]), ((2,4),[some 0, some 5, some 3, some 2, none, some 4]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3, some 4]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3, some 4]), ((4,5),[some 0, some 1, some 2, some 3, some 5, none, some 4]), ((4,6),[some 0, some 1, some 2, some 3, some 6, none, some 4]), ((5,6),[some 0, some 5, none, some 6, some 3, some 4])],[((4, 5),[0, 1, 2, 3, 5, 4]), ((4, 6),[0, 1, 2, 3, 6, 4]), ((2, 5),[0, 1, 2, 5, 3, 4]), ((2, 6),[0, 1, 2, 6, 3, 4]), ((1, 5),[0, 5, 1, 2, 3, 4]), ((1, 4),[0, 5, 3, 2, 1, 4]), ((1, 6),[0, 6, 1, 2, 3, 4])]⟩

private theorem check03 : C14FourCount2.Verified rule03 16 := by decide +kernel

theorem exclude03 {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 10≤δ) (credit : 12≤δ+surplus) (long : 8≤p) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ (p=11 ∧ i.val+7=j.val))
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex j))
    (b c : Exterior P Q apart) (different : b≠c)
    (b1 : G.Adj (Q.vertex 0) b.val.val) (b2 : G.Adj (Q.vertex 3) b.val.val)
    (c1 : G.Adj (Q.vertex 0) c.val.val) (c2 : G.Adj (Q.vertex 3) c.val.val) : False := by
  classical
  let tags := pair b c
  have tagsInj := inj b c different
  obtain ⟨once,avoided⟩ := C14FourCount2.geometry tags tagsInj

  have physical (x y : Fin 7) (edge : adjacency C14FourPair03.edges x y) :
      G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
    have main (x y : Fin 7) (e : (x,y)∈C14FourPair03.edges) :
        G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
      simp [C14FourPair03.edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact b1
      · exact c1
      · exact Q.step 1
      · exact Q.step 2
      · exact Q.step 3
      · exact b2
      · exact c2
    exact edge.elim (main x y) (fun e=>(main y x e).symm)

  have pay := C14FourPair03.score G P (C14FourCount2.labels tags) once avoided physical standard long roof i j gap enter leave
  unfold C14FourPair03.cap at pay
  refine C14FourCount2.exclude G minimum margin credit P Q apart detour tags tagsInj rule03 check03 physical ?_
  change (∑ r : Fin 5,contacts P (C14FourCount2.labels tags (C14FourPair03.pick r)))+16<p+18+2
  omega

#print axioms exclude03

private def rule13 : C14FourCount2.Rule :=
  ⟨C14FourPair13.edges,C14FourPair13.pick,[((0,1),[some 0, none, some 1, some 2, some 3, some 4]), ((0,2),[some 0, none, some 2, some 1, some 5, some 3, some 4]), ((0,5),[some 0, none, some 5, some 1, some 2, some 3, some 4]), ((0,6),[some 0, none, some 6, some 1, some 2, some 3, some 4]), ((1,2),[some 0, some 1, none, some 2, some 3, some 4]), ((1,5),[some 0, some 1, none, some 5, some 3, some 4]), ((1,6),[some 0, some 1, none, some 6, some 3, some 4]), ((2,5),[some 0, some 1, some 2, none, some 5, some 3, some 4]), ((2,6),[some 0, some 1, some 2, none, some 6, some 3, some 4]), ((5,6),[some 0, some 1, some 5, none, some 6, some 3, some 4])],[((4, 5),[0, 1, 2, 3, 5, 4]), ((4, 6),[0, 1, 2, 3, 6, 4]), ((2, 5),[0, 1, 2, 5, 3, 4]), ((2, 6),[0, 1, 2, 6, 3, 4]), ((2, 4),[0, 1, 5, 3, 2, 4]), ((5, 6),[0, 1, 5, 6, 3, 4]), ((0, 2),[0, 2, 1, 5, 3, 4]), ((0, 5),[0, 5, 1, 2, 3, 4]), ((0, 6),[0, 6, 1, 2, 3, 4])]⟩

private theorem check13 : C14FourCount2.Verified rule13 15 := by decide +kernel

theorem exclude13 {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 10≤δ) (credit : 12≤δ+surplus) (long : 8≤p) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ (p=11 ∧ i.val+7=j.val))
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex j))
    (b c : Exterior P Q apart) (different : b≠c)
    (b1 : G.Adj (Q.vertex 1) b.val.val) (b2 : G.Adj (Q.vertex 3) b.val.val)
    (c1 : G.Adj (Q.vertex 1) c.val.val) (c2 : G.Adj (Q.vertex 3) c.val.val) : False := by
  classical
  let tags := pair b c
  have tagsInj := inj b c different
  obtain ⟨once,avoided⟩ := C14FourCount2.geometry tags tagsInj

  have physical (x y : Fin 7) (edge : adjacency C14FourPair13.edges x y) :
      G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
    have main (x y : Fin 7) (e : (x,y)∈C14FourPair13.edges) :
        G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
      simp [C14FourPair13.edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact Q.step 1
      · exact b1
      · exact c1
      · exact Q.step 2
      · exact Q.step 3
      · exact b2
      · exact c2
    exact edge.elim (main x y) (fun e=>(main y x e).symm)

  have pay := C14FourPair13.score G P (C14FourCount2.labels tags) once avoided physical standard long roof i j gap enter leave
  unfold C14FourPair13.cap at pay
  refine C14FourCount2.exclude G minimum margin credit P Q apart detour tags tagsInj rule13 check13 physical ?_
  change (∑ r : Fin 5,contacts P (C14FourCount2.labels tags (C14FourPair13.pick r)))+15<p+18+2
  omega

#print axioms exclude13

private def rule14 : C14FourCount2.Rule :=
  ⟨C14FourPair14.edges,C14FourPair14.pick,[((0,2),[some 0, none, some 2, some 1, some 5, some 4]), ((0,3),[some 0, none, some 3, some 2, some 1, some 5, some 4]), ((0,5),[some 0, none, some 5, some 1, some 2, some 3, some 4]), ((0,6),[some 0, none, some 6, some 1, some 2, some 3, some 4]), ((2,3),[some 0, some 1, some 2, none, some 3, some 4]), ((2,5),[some 0, some 1, some 2, none, some 5, some 4]), ((2,6),[some 0, some 1, some 2, none, some 6, some 4]), ((3,5),[some 0, some 1, some 2, some 3, none, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((5,6),[some 0, some 1, some 5, none, some 6, some 4])],[((3, 5),[0, 1, 2, 3, 5, 4]), ((3, 6),[0, 1, 2, 3, 6, 4]), ((2, 5),[0, 1, 5, 2, 3, 4]), ((2, 6),[0, 1, 6, 2, 3, 4]), ((0, 3),[0, 3, 2, 1, 5, 4]), ((0, 5),[0, 5, 1, 2, 3, 4]), ((0, 6),[0, 6, 1, 2, 3, 4])]⟩

private theorem check14 : C14FourCount2.Verified rule14 16 := by decide +kernel

theorem exclude14 {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 10≤δ) (credit : 12≤δ+surplus) (long : 8≤p) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ (p=11 ∧ i.val+7=j.val))
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex j))
    (b c : Exterior P Q apart) (different : b≠c)
    (b1 : G.Adj (Q.vertex 1) b.val.val) (b2 : G.Adj (Q.vertex 4) b.val.val)
    (c1 : G.Adj (Q.vertex 1) c.val.val) (c2 : G.Adj (Q.vertex 4) c.val.val) : False := by
  classical
  let tags := pair b c
  have tagsInj := inj b c different
  obtain ⟨once,avoided⟩ := C14FourCount2.geometry tags tagsInj

  have physical (x y : Fin 7) (edge : adjacency C14FourPair14.edges x y) :
      G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
    have main (x y : Fin 7) (e : (x,y)∈C14FourPair14.edges) :
        G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
      simp [C14FourPair14.edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact Q.step 1
      · exact b1
      · exact c1
      · exact Q.step 2
      · exact Q.step 3
      · exact b2
      · exact c2
    exact edge.elim (main x y) (fun e=>(main y x e).symm)

  have pay := C14FourPair14.score G P (C14FourCount2.labels tags) once avoided physical standard long roof i j gap enter leave
  unfold C14FourPair14.cap at pay
  refine C14FourCount2.exclude G minimum margin credit P Q apart detour tags tagsInj rule14 check14 physical ?_
  change (∑ r : Fin 5,contacts P (C14FourCount2.labels tags (C14FourPair14.pick r)))+16<p+18+2
  omega

#print axioms exclude14

private def rule04 : C14FourCount4.Rule :=
  ⟨C14FourPair04.edges,C14FourPair04.pick,[((2,3),[some 0, some 1, some 2, none, some 3, some 4]), ((2,6),[some 0, some 1, some 2, none, some 6, some 4]), ((2,7),[some 0, some 1, some 7, none, some 2, some 3, some 4]), ((2,8),[some 0, some 1, some 2, none, some 8, some 5, some 4]), ((3,6),[some 0, some 1, some 2, some 3, none, some 6, some 4]), ((3,7),[some 0, some 1, some 7, none, some 3, some 4]), ((3,8),[some 0, some 5, some 8, none, some 3, some 4]), ((6,7),[some 0, some 1, some 7, none, some 6, some 4]), ((6,8),[some 0, some 5, some 8, none, some 6, some 4]), ((7,8),[some 0, some 1, some 7, none, some 8, some 5, some 4])],[((3, 5),[0, 1, 2, 3, 5, 4]), ((3, 6),[0, 1, 2, 3, 6, 4]), ((3, 8),[0, 1, 2, 3, 8, 5, 4]), ((2, 8),[0, 1, 2, 8, 5, 4]), ((2, 7),[0, 1, 7, 2, 3, 4]), ((7, 8),[0, 1, 7, 8, 5, 4]), ((1, 5),[0, 5, 1, 2, 3, 4]), ((5, 7),[0, 5, 7, 1, 2, 3, 4]), ((1, 8),[0, 5, 8, 1, 2, 3, 4]), ((1, 6),[0, 6, 1, 2, 3, 4]), ((6, 7),[0, 6, 7, 1, 2, 3, 4]), ((0, 7),[0, 7, 1, 2, 3, 4])]⟩

private theorem check04 : C14FourCount4.Verified rule04 23 := by decide +kernel

theorem exclude04 {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 10≤δ) (credit : 12≤δ+surplus) (long : 8≤p) (roof : p≤11)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 5) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (i j : Fin (p+1)) (gap : i.val+6=j.val ∨ (p=11 ∧ i.val+7=j.val))
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex 4) (P.vertex j))
    (b c : Exterior P Q apart) (different : b≠c)
    (b1 : G.Adj (Q.vertex 0) b.val.val) (b2 : G.Adj (Q.vertex 4) b.val.val)
    (c1 : G.Adj (Q.vertex 0) c.val.val) (c2 : G.Adj (Q.vertex 4) c.val.val) : False := by
  classical
  let tags := pair b c
  have tagsInj := inj b c different
  obtain ⟨once,avoided⟩ := C14FourCount2.geometry tags tagsInj

  have physical (x y : Fin 7) (edge : adjacency C14FourAnchor1.edges x y) :
      G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
    have main (x y : Fin 7) (e : (x,y)∈C14FourAnchor1.edges) :
        G.Adj (C14FourCount2.labels tags x) (C14FourCount2.labels tags y) := by
      simp [C14FourAnchor1.edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact b1
      · exact c1
      · exact Q.step 1
      · exact Q.step 2
      · exact Q.step 3
      · exact b2
      · exact c2
    exact edge.elim (main x y) (fun e=>(main y x e).symm)

  have one := C14FourAnchor1.score G P (C14FourCount2.labels tags) once avoided physical standard long roof i j gap enter leave
  have five := C14FourAnchor5.score G P (C14FourCount2.labels tags) once avoided physical standard long roof i j gap enter leave
  rw [show (Finset.univ : Finset (Fin 1))={0} by decide,Finset.sum_singleton] at one five
  change contacts P (Q.vertex 1)≤4 at one
  change contacts P b.val.val≤2 at five
  have lowOne : contacts P (Q.vertex 1)+contacts Q (Q.vertex 1)<δ := by
    have qCap := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q (1 : Fin 5)
    omega
  have off (y : Exterior P Q apart) (edge : G.Adj (Q.vertex 0) y.val.val) :
      ¬G.Adj (Q.vertex 1) y.val.val := by
    intro e
    exact ShortWindowDetours.no_lifted_extension P Q apart detour
      (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ hit=>hit.symm)
        (liftOutside P Q apart) y.val y.property 0 1 (by decide) edge.symm e.symm)
  obtain ⟨z,zb,zc,anchor⟩ := at_core G minimum stock roof P Q apart standard b c 1 lowOne (off b b1) (off c c1)
  let excluded : Finset (Exterior P Q apart) := {c,z}
  have few : excluded.card≤2 := by
    have bound := Finset.card_insert_le c ({z} : Finset (Exterior P Q apart))
    rw [Finset.card_singleton] at bound
    exact bound
  have qCap : contacts Q b.val.val≤5 := by
    have bound := Fintype.card_le_of_injective (fun i : {k : Fin 5 // G.Adj b.val.val (Q.vertex k)} => i.val) Subtype.val_injective
    rw [Fintype.card_fin] at bound
    exact bound
  obtain ⟨u,fresh,secondAnchor⟩ := at_witness G minimum stock roof P Q apart standard b qCap five excluded few
  have ub : u≠b := by
    intro eq
    subst u
    exact G.irrefl secondAnchor
  have apartTags : u≠b ∧ u≠c ∧ u≠z := ⟨ub,by simpa [excluded] using fresh⟩
  let tags := extras b c z u
  have tagsInj := extras_inj b c z u different zb zc apartTags.1 apartTags.2.1 apartTags.2.2
  obtain ⟨once,avoided⟩ := C14FourCount4.geometry tags tagsInj

  have physical (x y : Fin 9) (edge : adjacency C14FourPair04.edges x y) :
      G.Adj (C14FourCount4.labels tags x) (C14FourCount4.labels tags y) := by
    have main (x y : Fin 9) (e : (x,y)∈C14FourPair04.edges) :
        G.Adj (C14FourCount4.labels tags x) (C14FourCount4.labels tags y) := by
      simp [C14FourPair04.edges] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Q.step 0
      · exact b1
      · exact c1
      · exact Q.step 1
      · exact anchor
      · exact Q.step 2
      · exact Q.step 3
      · exact b2
      · exact c2
      · exact secondAnchor
    exact edge.elim (main x y) (fun e=>(main y x e).symm)

  have pay := C14FourPair04.score G P (C14FourCount4.labels tags) once avoided physical standard long roof i j gap enter leave
  unfold C14FourPair04.cap at pay
  refine C14FourCount4.exclude G minimum margin credit P Q apart detour tags tagsInj rule04 check04 physical ?_
  change (∑ r : Fin 5,contacts P (C14FourCount4.labels tags (C14FourPair04.pick r)))+23<p+18+4
  omega

#print axioms exclude04
end Erdos556External.C14FourRepeat
